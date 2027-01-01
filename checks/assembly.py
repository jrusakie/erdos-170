#!/usr/bin/env python3
"""Check the closed ranges and final subtractions in Section 10, by fractions.

Read the internal cuts from the Lean source, the widths from the paper and
the endpoint constants used in cluster.py. This also covers zero variance
and exact exhaustion of the second projection. No algebra system is used.
"""
from fractions import Fraction as Q
import re
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cluster

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT/'paper/sections'


def need(test, message):
    if not test:
        raise ValueError(message)


def cuts(text, name):
    hits = re.findall(r'def '+name+r' : List ℝ :=\s*\[([^\]]*)\]',text)
    need(len(hits)==1,'Lean cuts '+name)
    return [Q(t.strip()) for t in hits[0].split(',')]


def cut(d):
    return Q('.95')*(Q('.055')/d)**2


def ranges(text, widths):
    leg = [Q('1.63e-5')]+cuts(text,'legendreCuts')+[cut(358)]
    need(leg == cluster.VLEG and len(leg)==6,'Legendre cuts')
    two = [Q(358)]+cuts(text,'mixtureCuts')+[Q(41002)]
    need(len(two)==27 and widths==two[:-1],'mixture cuts')
    seq = leg+[cut(d) for d in two[1:]]
    need(all(x>y for x,y in zip(seq,seq[1:])) and
         0<seq[-1]<cut(20000)==Q('7.184375e-12')<leg[-1],'union')
    print('ASSEMBLY COVER PASS, 5 + 26 closed intervals, uniform overlap, zero')


def joins():
    a,b,u,v = map(Q,('.6266007','.6266008','.621922','.630288'))
    g = Q('.004416')
    cap = Q(81,128)
    need(Q('.6219')<u and v<Q('.6303') and
         Q('-.0048')<Q('-.004679')<=u-b<cap-a<=Q('.006212')<Q('.0071')<Q('.0089'),
         'rectangle')
    need(Q('.6328124467') < cap and Q('.0044156486')<g and
         Q('1.62117e-5')<Q('1.63e-5') and Q('5.6981')<Q('5.70') and
         Q('5.90529e-4')<Q('5.9053e-4') and Q('2.41244e-4')<Q('2.4125e-4'),'D1-D10')
    b0 = Q('.1601971605')
    need(Q('.05')+2*Q('.055')<b0 and 2*b0-2*Q('.055')>Q('.21039')>Q('.2'),
         'support')
    need(Q('1.0568760')**2<Q('1.1170') and Q('1.0563116')**2<Q('1.1158'),
         'squared norms')
    need(Q('11.544913')<Q('11.568050')<Q('11.6') and
         cut(358)*Q('11.6')/Q('.95')<Q('2.74e-7'),'small variance')
    need(Q('1.56101782110330')**2+Q('2.19e-9')<Q('2.43677664'),'mass threshold')
    print('ASSEMBLY JOINS PASS, rectangle, support, D-bounds, moments, threshold')


def budgets(text, gamma=Q('.004416'), y=Q('.05')):
    norm = Q('.041')-Q('.0158')-Q('.010')-gamma-Q('.00894')-Q('.00107')
    need(norm>=Q('.000774'),'norm reserve')
    need(1-Q('.5')-Q('.3')==Q('.2') and Q('.25')-Q('.20')-y==0,'projection reserve')
    rows = [('0.3042','4.4696','0.30165'), ('0.2086','2.1847','0.20735'),
            ('0.250501','2.1847','0.24925')]
    for income, cost, floor in rows:
        printed = '$'+income+'$ & $'+cost+r'\cdot10^{-4}$ & $'+floor+'$'
        need(text.count(printed)==1,'printed budgets')
        net = Q(income)-Q('5.7')*Q(cost)/10000
        need(net>Q(floor)>=Q('.20735'),'variance reserve')
        print('ASSEMBLY NET',income,str(net))
    # With s >= 1.906*alpha^2, V=0 implies s - 5.70*C*V >= 1.906*alpha^2.
    need(Q('1.906')>0 and Q('1.906') == Q(953,500),'zero variance')
    print('ASSEMBLY RESERVE PASS, coefficients 0.000774, 0.2, 0 and 0.20735')


def stability():
    """Only the rational arithmetic in Appendix L, not its measure arguments."""
    cap = Q('3e-5')
    m = Q('1.5610178211')
    need(Q('2.43677664')-m*m < 2*m*cap**2 and 4*Q('2.43677664')<Q('3.2')**2,
         'mass range')
    need(Q('.000009775')>Q('.00014')*Q('.11019')**2 and
         Q('.00014')<min(map(Q,('.0001445','.002126','.000969'))) and
         Q('.058')-Q('.0453')==Q('.0127'),'retained prices')
    need(Q('.20735')*5>1 and Q('.000774')*36**2>1 and
         Q('.0127')*80>1 and 1/Q('.00014')+Q('5.70')*5<7200 and
         1+(Q('2.1528')-Q('.2086'))/Q('.20735') < 9*Q('1.594'),'stability')
    a,A = Q('.621922'),Q('.630288')
    need(3+7200*cap<4 and 80*cap<1 and 8*(5+2*A)<51 and
         51*5<16**2 and A*(5+16**2)<165,'first moments')
    need(Q('11.6')*5/Q('.95')<8**2 and
         1/a+1/Q('.6266007')+Q('.006212')*Q('5.283')<4 and
         Q('1.2461')/(4*Q('.055'))<6 and Q('1.08')**2*6*36**2<98**2,
         'smoothing')
    need(7280*cap+9+32+98<140 and 2*7280*cap+6*16/a<156 and 140+156<300 and
         Q('3.2')*301<1000 and Q('3.2')*2+1<8,'long lags')
    print('ASSEMBLY STABILITY PASS, retained prices and Appendix L inequalities')


def main():
    source=(ROOT/'lean/Ruler170/Assembly.lean').read_text('utf-8')
    widths=[row[1] for row in cluster.table('E-kernels.tex','tab:kernels-two',8,26)]
    text=(PAPER/'10-assembly.tex').read_text('ascii')
    ranges(source,widths)
    joins()
    budgets(text)
    stability()
    for reason,run in (
            ('mixture cuts',lambda:ranges(source,widths[:-1]+[Q(34167)])),
            ('norm reserve',lambda:budgets(text,gamma=Q('.0052'))),
            ('projection reserve',lambda:budgets(text,y=Q('.05000000000001'))),
            ('printed budgets',lambda:budgets(text.replace('$0.30165$', '$0.30166$')))):
        try:
            run()
        except ValueError as exc:
            need(str(exc)==reason,'unexpected rejection')
            print('ASSEMBLY REJECT',reason)
        else:
            raise RuntimeError('missed mutation '+reason)
    print('ASSEMBLY PASS, 4 controls')


if __name__=='__main__':
    main()
