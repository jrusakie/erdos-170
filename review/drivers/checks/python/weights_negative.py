"""Construct the six intentionally false tests from the unchanged weight specification."""
def need(predicate, reason):
    if not predicate:
        raise ValueError(reason)


def changes(s):
    mark='end WeightSpec\n'
    need(s.count(mark)==1,'final')
    prefix,after=s.split(mark)
    formula=s[s.index('def valid '):s.index('instance (m A ')]
    tests=s[s.index('abbrev Tests '):s.index('abbrev Approximates ')]
    spots=[]
    def add(statement,term):
        nonlocal prefix
        prefix+='\n'+statement+' :=\n'
        spots.append(prefix.count('\n')+1)
        prefix+='  '+term+'\n'
    for name,before,bad in [('backward','v i ≤ v j','v j ≤ v i'),
                             ('lastLag','∀ j ∈ Finset.range m,\n    m^3','∀ j ∈ Finset.range (m-1),\n    m^3'),
                             ('square','m^3','m^2')]:
        need(formula.count(before)==1,before)
        prefix+=formula.replace('def valid ','def '+name+' ').replace(before,bad)
        add('example (m A : ℕ) (v : ℕ → ℕ) : Weights.Valid m A v = '+name+' m A v','rfl')
    need(tests.count('≤ D m')==1,'extremo')
    prefix+=tests.replace('Tests ','StrictTests ').replace('≤ D m','< D m')
    add('example : ∀ x : ℝ, Target Question.F x ↔ StrictTests x','@Weights.integer_criterion')
    add('example : Target Question.F value',
        '@id (False → Target Question.F value) (fun _ => @Weights.limit)')
    add('example : Tendsto (fun n : ℕ ↦ (Question.F (2*n) : ℝ) / Real.sqrt (2*n : ℕ)) '+
        'atTop (𝓝 value)','@Weights.limit')
    return prefix+'\n'+mark+after,spots
