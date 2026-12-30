#!/usr/bin/env python3
"""Read the graph written by Audit.lean, and check the export with Nanoda.

usage: audit.py graph SPEC WORK REPORTS
       audit.py export SPEC WORK EXPORTER
       audit.py nanoda SPEC WORK REPORTS CHECKER

graph   every expected declaration is present with its kind, and every declaration
        of the package depends on no axiom outside propext, Classical.choice and
        Quot.sound. Writes REPORTS/axioms-expected.tsv and REPORTS/axioms-all.tsv.
export  writes WORK/main.ndjson with `leanexport`, for all declarations of the
        package and everything they use.
nanoda  the export has exactly the declarations of the graph; Nanoda accepts it;
        and for each of the ten selected theorems Nanoda accepts the export cut after
        that theorem and rejects the same input when the type of the theorem is
        replaced by `False`, or its proof by `True.intro`.
"""
from array import array
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
LIMIT, MINIMUM = 'Erdos170.erdos170', 'Erdos170.erdos170.minimum'
MAIN = [LIMIT, MINIMUM, LIMIT + '.prefix', LIMIT + '.quintic', 'Ruler170.Balanced.seven',
        LIMIT + '.analytic_value',
        LIMIT + '.series_by_equations', LIMIT + '.regroup', LIMIT + '.read327', LIMIT + '.frequent']
TAGS = dict(zip(MAIN, ('limit', 'minimum', 'prefix', 'quintic', 'seven', 'analytic', 'digits', 'regroup',
                       'read327', 'frequent'), strict=True))
ROOT_MODULE = 'Erdos170'
LEAN = {'version': '4.36.0', 'githash': '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'}
# The numerical upper bound and its data must not enter the two main proofs.
AUXILIARY = ('Ruler170.Example.', 'Ruler170.Packed.', 'Ruler170.Unrestricted.')
WITNESS = AUXILIARY + ('Ruler170.Quintic.',)
CLOSURES = {
    'Ruler170.Balanced.quadratic':
        (['Ruler170.Balanced.projection','Ruler170.Balanced.maximum','Ruler170.Balanced.w_error',
          'Ruler170.Balanced.w_lag','Ruler170.Balanced.area','Ruler170.Balanced.interpolated',
          'Ruler170.Balanced.rectangle_error','SparseRulers.Reference.rulerConstant_eq_inf'],
         WITNESS + ('Erdos170.', 'Ruler170.Stationary.', 'Ruler170.Borel.', 'Ruler170.Branches.')),
    'Ruler170.Balanced.seven':
        (['Ruler170.Balanced.quadratic','Ruler170.Balanced.third','Ruler170.Balanced.asymmetric',
          'Ruler170.Arithmetic.u_eq',LIMIT + '.quintic','Ruler170.Regroup.six_blocks'],
         AUXILIARY + ('Ruler170.Stationary.Tables','Ruler170.Stationary.Series.',
                      'Ruler170.Branches.','Ruler170.Borel.','Ruler170.Stationary.Hundred')),
    'Ruler170.Balanced.readAt':
        (['Ruler170.Balanced.inspect'],WITNESS + ('Erdos170.','SparseRulers.','Ruler170.Stationary.',
         'Ruler170.Arithmetic.','Ruler170.value','Ruler170.numerator','Ruler170.count')),
    'Ruler170.Balanced.unbounded':
        (['Ruler170.Balanced.availability','Ruler170.Balanced.reported','Ruler170.Balanced.separated',
          'Ruler170.Balanced.quadratic','Ruler170.Balanced.asymmetric'],
         AUXILIARY + ('Ruler170.Stationary.Series.','Ruler170.Borel.','Ruler170.Branches.',
                      'Ruler170.Stationary.Hundred','Ruler170.Stationary.Tables')),
    LIMIT + '.frequent':
        ([LIMIT + '.algorithm','Ruler170.Balanced.unbounded','Ruler170.Stationary.Series.Narrow.accuracy',
          'Ruler170.Branches.Certificate','Ruler170.Borel.BlockTests'],
         AUXILIARY + ('Ruler170.Stationary.Hundred','Ruler170.Regroup.fineQ')),
    LIMIT + '.individuals':
        ([LIMIT + '.enclosures',LIMIT + '.hundred','Ruler170.Balanced.fixed','Ruler170.Balanced.read_cast',
          'Ruler170.Regroup.mid_precision','Ruler170.Regroup.fine_precision'],
         AUXILIARY + ('Ruler170.Stationary.Series.',)),
    'Ruler170.Regroup.sum':
        (['Ruler170.Regroup.block','Ruler170.Regroup.state','Ruler170.Regroup.choose'],
         WITNESS + ('Erdos170.', 'SparseRulers.', 'Ruler170.value', 'Ruler170.Stationary.',
                    'Ruler170.Arithmetic.', 'Ruler170.numerator', 'Ruler170.count', 'Ruler170.cut')),
    'Ruler170.Regroup.old':
        (['Ruler170.Regroup.recover', 'Ruler170.Regroup.select', 'Ruler170.Harmonic.head',
          'Ruler170.Arithmetic.delta_eq', 'Ruler170.Arithmetic.u_eq', 'Ruler170.rounded'],
         WITNESS + ('Ruler170.Stationary.', 'Ruler170.Branches.', 'Ruler170.Borel.')),
    LIMIT + '.regroup':
        ([LIMIT + '.algorithm', 'Ruler170.Regroup.old', 'Ruler170.Regroup.same',
          'Ruler170.Stationary.Series.Narrow.accuracy', 'Ruler170.Regroup.state',
          'Ruler170.Branches.Certificate', 'Ruler170.Borel.BlockTests'],
         WITNESS + ('Ruler170.Stationary.Hundred', 'Ruler170.Regroup.fineQ')),
    LIMIT + '.read135':
        ([LIMIT + '.enclosures', 'Ruler170.Regroup.middle', 'Ruler170.Regroup.readout',
          'Ruler170.Arithmetic.u_eq', 'Ruler170.Regroup.individual'],
         WITNESS + ('Ruler170.Stationary.Hundred', 'Ruler170.Stationary.Series.')),
    LIMIT + '.read327':
        ([LIMIT + '.hundred', 'Ruler170.Regroup.fine', 'Ruler170.Regroup.readout',
          'Ruler170.Regroup.state_cast', 'Ruler170.Regroup.individual',
          'Ruler170.Stationary.Hundred.digits'],
         WITNESS + ('Ruler170.Stationary.Series.',)),
    'Ruler170.Regroup.six_blocks':
        ([LIMIT + '.quintic', 'Ruler170.Harmonic.lower', 'Ruler170.Arithmetic.u_eq',
          'Ruler170.Regroup.individual'], ('Ruler170.Stationary.Tables', 'Ruler170.Stationary.Hundred',
                                         'Ruler170.Branches.', 'Ruler170.Borel.')),
    LIMIT + '.quintic':
        (['Ruler170.Quintic.coverage', 'Ruler170.Quintic.on_window', 'Ruler170.Quintic.mass',
          'Ruler170.Quintic.left_bound', 'Ruler170.Quintic.middle_bound',
          'Ruler170.Quintic.right_bound', 'Ruler170.Quintic.last_bound',
          'Ruler170.Quintic.primitiveProd', 'Ruler170.Profile.Trial.sufficient',
          'Ruler170.Profile.Trial.convolution_density', 'SparseRulers.Reference.rulerConstant_le_mass'],
         AUXILIARY + ('Ruler170.Branches.', 'Ruler170.Borel.', 'Ruler170.Stationary.Tables',
                      'Ruler170.Stationary.Hundred', 'Ruler170.Stationary.Series.')),
    LIMIT + '.prefix':
        (['Ruler170.Example.upper', 'Ruler170.Harmonic.bounds',
          'Ruler170.Harmonic.head', 'Ruler170.Harmonic.next', 'Ruler170.value_eq'],
         ('Ruler170.Stationary.', 'Ruler170.Branches.', 'Ruler170.Borel.')),
    LIMIT + '.hundred_upper':
        ([LIMIT + '.equation_upper', 'Ruler170.Stationary.Tables.select',
          'Ruler170.Stationary.Hundred.digits'], WITNESS + ('Ruler170.Branches.', 'Ruler170.Borel.')),
    LIMIT + '.by_equations':
        ([LIMIT + '.from_certificates', 'Ruler170.Stationary.Tables.select',
          'Ruler170.Borel.pointwise', 'Ruler170.Stationary.Arc.value_unique',
          'Ruler170.Branches.Certificate', 'Ruler170.Borel.BlockTests'],
         WITNESS + ('Ruler170.Stationary.Hundred', 'Ruler170.Stationary.Series.')),
    LIMIT + '.analytic_value':
        ([LIMIT + '.by_equations', 'Ruler170.Stationary.Hundred.digits',
          'Ruler170.Stationary.Series.Narrow.accuracy', 'Ruler170.Borel.pointwise',
          'Ruler170.Reduction.global_conclusion'], WITNESS),
    LIMIT + '.series_by_equations':
        ([LIMIT + '.by_equations', 'Ruler170.Stationary.Series.Narrow.expansion_eq',
          'Ruler170.Stationary.Series.Narrow.accuracy', 'Ruler170.Stationary.Series.Narrow.ternary',
          'Ruler170.Stationary.Series.Narrow.digits', 'Ruler170.Stationary.Series.Narrow.error',
          'Ruler170.Stationary.Series.Narrow.series'],
         WITNESS + ('Ruler170.Stationary.Hundred', 'Ruler170.Stationary.mass100')),
    'Ruler170.Stationary.Tables.select':
        (['Ruler170.Stationary.Arc.solve', 'Ruler170.Stationary.Arc.unique',
          'Ruler170.Stationary.Cells.resolvent', 'Ruler170.Stationary.Tables.arc'],
         WITNESS + ('Erdos170.', 'SparseRulers.', 'Ruler170.Borel.', 'Ruler170.Branches.')),
    'Ruler170.Stationary.Series.Narrow.accuracy':
        (['Ruler170.Stationary.Series.Narrow.solve_spec', 'Ruler170.Stationary.Cells.invert_spec',
          'Ruler170.Stationary.Arc.approximate', 'Ruler170.Rate.accuracy'],
         WITNESS + ('Erdos170.', 'SparseRulers.', 'Ruler170.Borel.', 'Ruler170.Branches.')),
    'Ruler170.Borel.pointwise':
        (['Ruler170.Branches.locate', 'Ruler170.Borel.Setting.certificate',
          'Ruler170.Borel.Smoothed.decomposition', 'Ruler170.Borel.Smoothed.cluster_bound',
          'Ruler170.Borel.Smoothed.gap_payment', 'Ruler170.Borel.Smoothed.excess_payment',
          'Ruler170.Borel.Setting.leakage_bound', 'Ruler170.Gram.positive',
          'Ruler170.Borel.Smoothed.Projected.costs', 'Ruler170.Borel.Smoothed.quadratic_bound',
          'Ruler170.Spectral.agree', 'Ruler170.Spectral.canonical'], WITNESS + ('Erdos170.',)),
    'Ruler170.Branches.locate':
        (['Ruler170.Harmonic.exact_power', 'Ruler170.Harmonic.Arch.inequality',
          'Ruler170.Quadrature.atoms', 'Ruler170.Quadrature.eliminate',
          'Ruler170.Branches.frame', 'Ruler170.Branches.consequences'], WITNESS + ('Erdos170.',)),
    # A generic numerical implication, checked separately from the hypothesis it helps verify.
    'Ruler170.Branches.Frame.bernstein':
        (['Ruler170.Bernstein.Segment.Checked.pay', 'Ruler170.Branches.Frame.dual'],
         WITNESS + ('Erdos170.',)),
    # The independent specification by equations contains no ruler, value table or evaluator.
    'Ruler170.Stationary.number':
        (['Ruler170.Stationary.Value', 'Ruler170.Stationary.Solution',
          'Ruler170.Stationary.Candidate', 'Ruler170.Stationary.Adjoint',
          'Ruler170.Stationary.defect', 'Ruler170.Stationary.quintic', 'Ruler170.phi'],
         WITNESS + ('Erdos170.', 'SparseRulers.', 'Ruler170.value', 'Ruler170.Stationary.Tables',
                    'Ruler170.Stationary.printed', 'Ruler170.Stationary.Series.',
                    'Ruler170.Stationary.mass100', 'Ruler170.Borel.', 'Ruler170.Branches.')),
    # The digit rule does not consult the unique value, the trial tests or a precision table.
    'Ruler170.Stationary.Series.expansion':
        (['Ruler170.Stationary.Series.code', 'Ruler170.Stationary.Series.algorithm',
          'Ruler170.Stationary.Series.grow', 'Ruler170.Stationary.Cells.invert',
          'Ruler170.Rate.centre', 'Ruler170.Stationary.Mesh.grid'],
         WITNESS + ('Erdos170.', 'SparseRulers.', 'Ruler170.value', 'Ruler170.Stationary.Value',
                    'Ruler170.Stationary.number', 'Ruler170.Stationary.Solution',
                    'Ruler170.Stationary.Tables', 'Ruler170.Stationary.printed',
                    'Ruler170.Stationary.mid103', 'Ruler170.Stationary.mass100',
                    'Ruler170.Branches.', 'Ruler170.Borel.')),
    LIMIT: (['Erdos170.minimum_eq', 'Erdos170.erdos170.answer', 'SparseRulers.feasible_to_rulers',
             'SparseRulers.Reference.tendsto_ruler_minimum', 'SparseRulers.CyclicBasis.dense_periods',
             'SparseRulers.Reference.measure_of_ruler'], WITNESS),
    MINIMUM: (['Ruler170.Compactness.attained', 'Ruler170.Compactness.dominates',
               'Ruler170.Compactness.tendsto_corr', 'SparseRulers.Reference.rulerConstant_le_mass',
               'SparseRulers.Reference.exists_nearby_feasible'], WITNESS),
    'Erdos170.erdos170.upper_of_profile':
        (['SparseRulers.Reference.rulerConstant_le_mass', 'Ruler170.Profile.feasible',
          'Ruler170.Profile.mass', 'Ruler170.Profile.monotone', 'Ruler170.Profile.increment',
          'Ruler170.Profile.Trial.convolution_density'], WITNESS + ('Ruler170.Assembly.',)),
    'Erdos170.erdos170.from_certificates':
        (['Erdos170.erdos170.limit_of_estimates', 'Ruler170.Dual.localize',
          'Ruler170.Dual.Certificates', 'Ruler170.Profile.window',
          'Ruler170.Reduction.global_conclusion'], WITNESS),
    'Ruler170.Dual.localize':
        (['Ruler170.Dual.Certificate', 'Ruler170.Dual.estimates', 'Ruler170.Dual.half',
          'Ruler170.Identity.assemble', 'Ruler170.Identity.Decomposition',
          'Ruler170.Dual.discrepancy', 'Ruler170.Dual.average_properties',
          'Ruler170.Translation.gap', 'Ruler170.Translation.excess',
          'Ruler170.Translation.integrate', 'Ruler170.Translation.square',
          'Ruler170.Translation.pointwise', 'Ruler170.Translation.quartic',
          'Ruler170.Translation.early', 'Ruler170.Translation.middle',
          'Ruler170.Translation.final_cells',
          'Ruler170.Reduction.reflect_feasible'], WITNESS + ('Erdos170.',)),
    'Ruler170.Dual.half':
        (['Ruler170.Dual.both_sides', 'Ruler170.Dual.overflow_le',
          'Ruler170.Dual.slack_even', 'Ruler170.Dual.slack_support',
          'Ruler170.Dual.balance', 'Ruler170.Dual.correlation_eq',
          'Ruler170.Dual.cross_le'], WITNESS + ('Erdos170.', 'Ruler170.Assembly.')),
    'Ruler170.Identity.assemble':
        (['Ruler170.Identity.Terms.identity', 'Ruler170.Identity.Terms.cancel',
          'Ruler170.Identity.Terms.expand', 'Ruler170.Identity.Terms.split_RD',
          'Ruler170.Identity.Terms.gap_eq', 'Ruler170.Identity.Terms.mass_term',
          'Ruler170.Identity.Terms.condensation', 'Ruler170.Identity.Terms.collect_g',
          'Ruler170.Identity.Terms.collect_w', 'Ruler170.Identity.Terms.residual_g'],
         WITNESS + ('Erdos170.', 'SparseRulers.', 'Ruler170.Dual.')),
    'Ruler170.Dual.discrepancy':
        (['Ruler170.Dual.clipping', 'Ruler170.Dual.terminal_eq',
          'Ruler170.Dual.square_integral', 'Ruler170.Dual.cross_of_point',
          'Ruler170.Dual.Unsmoothed'], WITNESS + ('Erdos170.', 'Ruler170.Assembly.')),
    'Ruler170.Dual.average_properties':
        (['Ruler170.Dual.kernel_even', 'Ruler170.Dual.kernel_support',
          'Ruler170.Dual.kernel_mass', 'Ruler170.Dual.slack_support'],
         WITNESS + ('Erdos170.', 'Ruler170.Assembly.')),
    'Erdos170.erdos170.limit_of_estimates':
        ([LIMIT, 'Erdos170.erdos170.identification'], WITNESS),
    'Erdos170.erdos170.identification':
        (['Erdos170.erdos170.upper_of_profile', 'Ruler170.Compactness.attained',
          'Ruler170.Reduction.global_conclusion'], WITNESS),
    'Ruler170.Reduction.global_conclusion':
        (['Ruler170.Reduction.Localized', 'Ruler170.Reduction.reflect_feasible',
          'Ruler170.Reduction.mass_reflect', 'Ruler170.Reduction.involution',
          'Ruler170.Assembly.above_cutoff', 'Ruler170.Reduction.local_conclusion',
          'Ruler170.Reduction.estimates_imply_stability', 'Ruler170.Profile.tail_rigidity',
          'Ruler170.Assembly.from_estimates'], WITNESS + ('Erdos170.',)),
    'Ruler170.Reduction.estimates_imply_stability':
        (['Ruler170.Reduction.Stability', 'Ruler170.Reduction.Estimates',
          'Ruler170.Reduction.square_control', 'Ruler170.Reduction.point_cluster',
          'Ruler170.Assembly.reserve', 'Ruler170.Endpoint.no_initial_gap'],
         WITNESS + ('Erdos170.',)),
    'Ruler170.Profile.dominates_of_tail':
        (['Ruler170.Endpoint.atom_lower_of_tail', 'Ruler170.Profile.flat',
          'Ruler170.Profile.tail', 'Ruler170.Endpoint.masses'],
         WITNESS + ('Erdos170.', 'Ruler170.Assembly.')),
    'Ruler170.Endpoint.no_gap_mass':
        (['Ruler170.Endpoint.masses', 'SparseRulers.Feasible'], WITNESS + ('Erdos170.',)),
    'Ruler170.Rate.accuracy':
        (['Ruler170.Rate.bracket', 'Ruler170.Rate.retain', 'Ruler170.Rate.precision',
          'Ruler170.Rate.Accurate', 'Ruler170.Rate.Separated', 'Ruler170.Rate.centre'],
         WITNESS + ('SparseRulers.', 'Erdos170.')),
    'Ruler170.Assembly.from_estimates':
        (['Ruler170.Assembly.margin', 'Ruler170.Assembly.reserve', 'Ruler170.Assembly.conclude'],
         WITNESS + ('SparseRulers.', 'Erdos170.')),
    # The answer is defined by integer arithmetic. It mentions neither rulers nor measures.
    'Erdos170.erdos170.answer': (['Ruler170.value', 'Ruler170.digit', 'Ruler170.numerator', 'Ruler170.count'],
                                 ('SparseRulers.', 'Erdos170.F', 'Erdos170.Perfect',
                                  'Ruler170.Stationary.', 'Ruler170.Borel.', 'Ruler170.Branches.') + WITNESS),
}
PRINTED = MAIN + ['Ruler170.Balanced.quadratic', 'Ruler170.Balanced.asymmetric',
                  'Ruler170.Balanced.inspect', 'Ruler170.Balanced.readAt', 'Ruler170.Balanced.unbounded',
                  LIMIT + '.individuals', 'Ruler170.Quintic.coverage', 'Ruler170.Regroup.old', 'Ruler170.Regroup.six_blocks',
                  'Ruler170.Regroup.choose', 'Ruler170.Regroup.state', 'Ruler170.Regroup.sum',
                  'Ruler170.Regroup.recover', 'Ruler170.Arithmetic.u_eq', LIMIT + '.read135',
                  'Erdos170.erdos170.answer', 'Erdos170.PerfectRuler', 'Erdos170.PerfectRulersLengthN',
                  'Erdos170.F', 'SparseRulers.Feasible', 'SparseRulers.Reference.feasibleMasses',
                  'Ruler170.value', 'Erdos170.erdos170.upper_of_profile',
                  'Ruler170.Assembly.from_estimates', 'Ruler170.Endpoint.masses',
                  'Ruler170.Rate.accuracy', 'Ruler170.Rate.majorant',
                  'Erdos170.erdos170.identification',
                  'Erdos170.erdos170.limit_of_estimates',
                  'Ruler170.Reduction.global_conclusion',
                  'Ruler170.Reduction.estimates_imply_stability',
                  'Ruler170.Profile.tail_rigidity',
                  'Ruler170.Endpoint.atom_lower_of_tail',
                  'Ruler170.Reduction.Estimates',
                  'Ruler170.Reduction.Localized',
                  'Ruler170.Reduction.Stability',
                  'Erdos170.erdos170.from_certificates',
                  'Ruler170.Dual.half',
                  'Ruler170.Dual.kernel_moment',
                  'Ruler170.Dual.localize',
                  'Ruler170.Dual.discrepancy',
                  'Ruler170.Dual.Certificate',
                  'Ruler170.Dual.Certificates',
                  'Ruler170.Dual.Multiplier',
                  'Ruler170.Dual.Unsmoothed',
                  'Ruler170.Identity.assemble',
                  'Ruler170.Identity.Terms.identity',
                  'Ruler170.Identity.Terms.cancel',
                  'Ruler170.Identity.Decomposition',
                  'Ruler170.Translation.Enclosure', 'Ruler170.Translation.pointwise',
                  'Ruler170.Translation.integrate', 'Ruler170.Translation.GapData',
                  'Ruler170.Translation.ExcessData', 'Ruler170.Translation.gap',
                  'Ruler170.Translation.excess',
                  'Ruler170.Stationary.number',
                  'Ruler170.Stationary.Value',
                  'Ruler170.Stationary.Solution',
                  'Ruler170.Stationary.Candidate',
                  'Ruler170.Stationary.Adjoint',
                  'Ruler170.Stationary.Tables',
                  'Ruler170.Stationary.Mesh.Tests',
                  'Ruler170.Stationary.Arc',
                  'Ruler170.Stationary.Tangent',
                  'Ruler170.Stationary.Trial',
                  'Ruler170.Stationary.Series.Narrow',
                  'Ruler170.Stationary.Series.algorithm',
                  'Ruler170.Stationary.Series.code',
                  'Ruler170.Stationary.Series.bit',
                  'Ruler170.Stationary.Series.summand',
                  'Ruler170.Stationary.Series.expansion',
                  'Ruler170.Stationary.Hundred',
                  'Ruler170.Stationary.Places',
                  'Ruler170.Branches.Certificate',
                  'Ruler170.Branches.Schedule',
                  'Ruler170.Branches.Checks',
                  'Ruler170.Branches.Frame',
                  'Ruler170.Borel.Setting',
                  'Ruler170.Borel.BlockTests',
                  'Ruler170.Borel.Setting.Charges',
                  'Ruler170.Borel.Setting.Estimates',
                  'Ruler170.Borel.KernelTests',
                  'Ruler170.Gram.Test',
                  'Ruler170.Gram.Data',
                  'Ruler170.Spectral.Grid.Valid',
                  'Ruler170.Borel.Smoothed.Projected',
                  'Erdos170.erdos170.equation_upper',
                  'Erdos170.erdos170.hundred_upper',
                  'Erdos170.erdos170.by_equations',
                  'Erdos170.erdos170.algorithm',
                  'Ruler170.Stationary.Tables.select',
                  'Ruler170.Stationary.Series.Narrow.cell',
                  'Ruler170.Branches.locate',
                  'Ruler170.Branches.Frame.bernstein',
                  'Ruler170.Borel.pointwise',
                  'Ruler170.Spectral.agree',
                  'Ruler170.Borel.Smoothed.quadratic_bound']


def need(condition, message):
    if not condition:
        sys.exit('AUDIT FAIL ' + message)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def rows(path):
    return [line.split('\t') for line in path.read_text(encoding='utf-8').splitlines()]


def expected(spec):
    pairs = rows(spec / 'expected.tsv')
    table = {name: kind for kind, name in pairs}
    need(len(pairs) == len(table), 'duplicate expected declaration')
    need(set(CLOSURES).union(PRINTED) <= set(table), 'unregistered audit target')
    need(set(MAIN) <= set(table) and all(table[n] == 'thm' for n in MAIN), 'the main theorems must be expected')
    return table


def graph(spec, work, reports):
    nodes = rows(work / 'nodes.tsv')
    index = {name: i for i, (name, _, _) in enumerate(nodes)}
    need(len(index) == len(nodes), 'repeated declaration')
    local = (work / 'local.txt').read_text(encoding='utf-8').splitlines()
    modules = (spec / 'modules.txt').read_text(encoding='utf-8').split()
    need(set(local) == {n for n, m, _ in nodes if m in modules}, 'local declarations')
    # Only the root module may be without declarations. It imports the others.
    need({m for _, m, _ in nodes if m in modules} == set(modules) - {ROOT_MODULE}, 'a module without declarations')
    axioms = {n for n, _, k in nodes if k == 'axiom'}
    need(axioms == ALLOWED, 'axioms of the closure: ' + ', '.join(sorted(axioms)))
    for name, kind in expected(spec).items():
        need(name in index and name in set(local), 'missing declaration ' + name)
        need(nodes[index[name]][2] == kind, 'kind of ' + name)
    forward, backward, count = [array('I') for _ in nodes], [array('I') for _ in nodes], 0
    with (work / 'edges.tsv').open(encoding='utf-8') as f:
        for line in f:
            a, _, b = line.rstrip('\n').split('\t')
            forward[index[a]].append(index[b])
            backward[index[b]].append(index[a])
            count += 1

    def reach(table, start):
        todo, seen = [start], {start}
        while todo:
            for j in table[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return seen
    users = {a: reach(backward, index[a]) for a in ALLOWED}

    def used(name):
        return ','.join(sorted(a for a in ALLOWED if index[name] in users[a])) or '-'
    for name, (wanted, forbidden) in CLOSURES.items():
        names = {nodes[i][0] for i in reach(forward, index[name])}
        for other in wanted:
            need(other in names, name + ' does not use ' + other)
        for other in names:
            need(not other.startswith(forbidden), name + ' uses ' + other)
        print('CLOSURE', name, len(names), 'declarations,', len(names & set(local)), 'of this package')
    (reports / 'axioms-all.tsv').write_text(
        ''.join(n + '\t' + used(n) + '\n' for n in sorted(local)), encoding='utf-8')
    (reports / 'axioms-expected.tsv').write_text(
        ''.join(k + '\t' + n + '\t' + used(n) + '\n' for n, k in expected(spec).items()), encoding='utf-8')
    for name in expected(spec):
        print('AXIOMS', name, used(name))
    print('KINDS', dict(sorted(Counter(k for _, _, k in nodes).items())))
    print('AXIOM AUDIT PASS', len(expected(spec)), 'expected,', len(local), 'of the package,', len(nodes),
          'in the closure,', count, 'references')


def export(spec, work, exporter):
    local = (work / 'local.txt').read_text(encoding='utf-8').splitlines()
    need(set(expected(spec)) <= set(local), 'missing declaration')
    names = MAIN + sorted(set(local) - set(MAIN))
    clock = time.monotonic()
    env = dict(os.environ, LEAN_ABORT_ON_PANIC='1')
    with (work / 'main.ndjson').open('wb') as out:
        code = subprocess.run([exporter, ROOT_MODULE, '--', *names], stdout=out, env=env).returncode
    need(code == 0, 'the exporter failed')
    print('EXPORT', len(names), 'requested,', (work / 'main.ndjson').stat().st_size, 'bytes,',
          round(time.monotonic() - clock, 1), 's, exporter', digest(Path(exporter)))


def declarations(record):
    if 'inductive' in record:
        for group, kind in (('types', 'ind'), ('ctors', 'ctor'), ('recs', 'rec')):
            for item in record['inductive'][group]:
                yield kind, item
        return
    need(len(record) == 1, 'unknown record')
    (kind, item), = record.items()
    need(kind in ('thm', 'opaque', 'def', 'axiom', 'quot'), 'unknown declaration ' + kind)
    yield kind, item


def read_export(path):
    """Names and kinds, position of each main theorem, indices of False and True.intro."""
    names, found, cuts, constants = {0: ''}, {}, {}, {}
    with path.open('rb') as f:
        meta = json.loads(next(f))['meta']
        need(meta['lean'] == LEAN, 'the export comes from another Lean')
        print('FORMAT', json.dumps(meta, sort_keys=True))
        for number, line in enumerate(f, 1):
            if b'"ie":' in line:
                if len(constants) < 2 and b'"const":' in line:
                    record = json.loads(line)
                    name = names[record['const']['name']]
                    if name in ('False', 'True.intro'):
                        constants[name] = record['ie']
                continue
            if b'"il":' in line:
                continue
            record = json.loads(line)
            if 'in' in record:
                part = record.get('str', record.get('num'))
                prefix = names[part['pre']]
                last = str(part.get('str', part.get('i')))
                names[record['in']] = prefix + '.' + last if prefix else last
                continue
            for kind, item in declarations(record):
                name = names[item['name']]
                need(name not in found, 'exported twice ' + name)
                need(not item.get('isUnsafe', False) and item.get('safety', 'safe') == 'safe', 'unsafe ' + name)
                found[name] = kind
                if name in MAIN:
                    need(kind == 'thm' and len(constants) == 2, 'position of ' + name)
                    cuts[name] = (number, len(found), dict(constants))
    return found, cuts


def altered_input(path, name, cut, change):
    """The export up to the theorem, whose record is optionally changed."""
    with path.open('rb') as f:
        for number, line in enumerate(f):
            if number < cut:
                yield line
                continue
            record = json.loads(line)
            for field, value in change.items():
                need(record['thm'][field] != value, 'empty change')
                record['thm'][field] = value
            yield json.dumps(record, separators=(',', ':')).encode() + b'\n'
            return


def run_checker(checker, work, reports, tag, lines, printed=()):
    config = {'use_stdin': True, 'num_threads': 1, 'stack_size_bytes': 536870912,
              'permitted_axioms': sorted(ALLOWED), 'unpermitted_axiom_hard_error': True,
              'nat_extension': True, 'string_extension': True, 'print_success_message': True,
              'print_axioms': bool(printed)}
    if printed:
        config.update({'pp_declars': list(printed), 'pp_to_stdout': False,
                       'pp_output_path': str((reports / (tag + '.types.txt')).resolve()),
                       'pp_options': {'all': False, 'explicit': False, 'universes': False, 'notation': True,
                                      'proofs': False, 'indent': 2, 'width': 110, 'declar_sep': '\n\n'}})
        (reports / (tag + '.types.txt')).write_text('', encoding='utf-8')
    settings = work / (tag + '.json')
    settings.write_text(json.dumps(config, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    clock = time.monotonic()
    log = work / (tag + '.log')
    with log.open('wb') as sink:
        process = subprocess.Popen([checker, settings.resolve()], stdin=subprocess.PIPE, stdout=sink,
                                   stderr=subprocess.STDOUT, env=dict(os.environ, RUST_BACKTRACE='0'))
        try:
            for line in lines:
                process.stdin.write(line)
            process.stdin.close()
        except BrokenPipeError:
            pass
        code = process.wait()
    output = log.read_text(encoding='utf-8', errors='replace').strip()
    print('NANODA', tag, 'exit', code, round(time.monotonic() - clock, 1), 's:', ' '.join(output.split())[:260],
          flush=True)
    return code, output


def nanoda(spec, work, reports, checker):
    print('CHECKER', digest(Path(checker)))
    path = work / 'main.ndjson'
    found, cuts = read_export(path)
    nodes = {n: k for n, _, k in rows(work / 'nodes.tsv')}
    # Names with numeric parts are printed in guillemets by Lean and bare by the reader above.
    plain = {re.sub(r'«(\d+)»', r'\1', n): k for n, k in nodes.items()}
    need(set(found) == set(plain), 'inventories differ: ' + ' '.join(sorted(set(found) ^ set(plain))[:6]))
    need(found == plain, 'a declaration changes its kind')
    need({n for n, k in found.items() if k == 'axiom'} == ALLOWED, 'axioms in the export')
    print('EXPORT SHA256', digest(path), 'and', len(found), 'declarations, the same as in the graph')
    need(set(cuts) == set(MAIN), 'a main theorem is missing from the export')
    for name in MAIN:
        cut, count, constants = cuts[name]
        tag = TAGS[name]
        code, output = run_checker(checker, work, reports, tag + '-intact', altered_input(path, name, cut, {}))
        need(code == 0 and output == f'Checked {count} declarations with no errors', 'intact input rejected')
        for field, value in (('type', 'False'), ('value', 'True.intro')):
            change = {field: constants[value]}
            code, output = run_checker(checker, work, reports, f'{tag}-altered-{field}',
                                       altered_input(path, name, cut, change))
            need(code != 0 and 'assertion failed: self.def_eq(u, v)' in output,
                 f'altered {field} of {name} not rejected for the expected reason')
            print('REJECTED', name, field, 'replaced by', value)
    with path.open('rb') as full:
        code, output = run_checker(checker, work, reports, 'nanoda', full, PRINTED)
    need(code == 0 and output == f'Checked {len(found)} declarations with no errors', 'the export was rejected')
    types = (reports / 'nanoda.types.txt').read_text(encoding='utf-8')
    headers = re.findall(r'^(?:theorem|def|inductive) ([^\s{]+?)(?:\.\{[^}]*\})? ', types, re.M)
    need(headers == PRINTED, 'printed declarations ' + repr(headers))
    print('NANODA PASS', len(found), 'declarations,', len(MAIN), 'selected theorems,',
          2*len(MAIN), 'altered inputs rejected')


if __name__ == '__main__':
    mode, args = sys.argv[1], sys.argv[2:]
    if mode == 'graph' and len(args) == 3:
        graph(*map(Path, args))
    elif mode == 'export' and len(args) == 3:
        export(Path(args[0]), Path(args[1]), args[2])
    elif mode == 'nanoda' and len(args) == 4:
        nanoda(Path(args[0]), Path(args[1]), Path(args[2]), args[3])
    else:
        sys.exit(__doc__)
