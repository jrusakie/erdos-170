"""Generate the standalone comparison for Lean 4.36 and check the textual bridge.
This script never changes the reference or any module of the proof.
"""
from pathlib import Path
import hashlib,sys

base = Path(__file__).resolve().parents[1]
src = (base/'upstream/170.lean.txt').read_bytes()
if hashlib.sha256(src).hexdigest() != '83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011':
    sys.exit('wrong official source')
src = src.decode('utf-8')
st = (base/'Ruler170/Statement.lean').read_text(encoding='utf-8')
ans = (base/'Ruler170/Answer.lean').read_text(encoding='utf-8')
def between(s,left,right):
    if s.count(left) != 1 or right not in s.split(left,1)[1]:
        sys.exit('expected a unique block: '+left)
    return left + s.split(left,1)[1].split(right,1)[0]

raw=between(src,'open scoped Topology','def erdos170.answer')
official=raw.replace('@[category API, AMS 5]\n','')
if official != between(st,'open scoped Topology','/-- The upstream question'):
    sys.exit('the finite definitions changed')
part=between(src,'lemma erdos170 : Filter.Tendsto',' := by sorry')
if part != between(ans,'lemma erdos170 : Filter.Tendsto',' := by\n'):
    sys.exit('the main type changed')
slot=part.split(' : ',1)[1].replace('erdos170.answer','x')
if slot != between(st,'def Target (x : ℝ) : Prop :=\n  ','\n\n').split('\n  ',1)[1]:
    sys.exit('the target changed')
leech=(base/'Ruler170/Leech.lean').read_text(encoding="utf-8")
abbrevs=[]
for name in ['lower_bound','upper_bound']:
    b='noncomputable abbrev '+name+' := '
    line=between(src,b,'\n')
    if line!=between(leech,b,'\n'):sys.exit('changed abbreviation '+name)
    abbrevs.append(line)
bounds=between(src,'lemma erdos170.existing_bounds',' := by sorry')
if bounds!=between(leech,'lemma erdos170.existing_bounds',' :=\n'):
    sys.exit('existing_bounds header changed')
bs=bounds.split(' :\n',1)[1]
print('SOURCE definitions, F, target, final theorem headers and both abbreviations agree.')
out=Path(sys.argv[1])
out.mkdir(parents=True,exist_ok=True)
original=out/'FormalConjectures/ErdosProblems/170.lean'
original.parent.mkdir(exist_ok=True,parents=True)
if original.exists() and original.read_bytes()!=src.encode():sys.exit('wrong external file')
if not original.exists():original.write_bytes(src.encode())

bridge = src[:src.index('module\n')] + '''-- Adapted by checks/upstream.py. External comparison only.
import FormalConjectures.ErdosProblems.«170»

/-! Compare the actual upstream problem with the reconstructed definitions and type. -/
namespace Rebuilt
''' + st[st.index('open scoped Topology'):] + '''
namespace Erdos170
'''+'\n'.join(abbrevs)+'''
def Existing : Prop :=
'''+bs+'''
end Erdos170
end Rebuilt

open Lean Meta Elab Term

/-- Abstract the actual answer constant from the actual elaborated type.
The result is a function of x without the upstream placeholder. -/
elab "fcSlot%" : term => do
  let info ← getConstInfo `Erdos170.erdos170
  let answer ← getConstInfo `Erdos170.erdos170.answer
  unless (info.type.find? (fun e => e.isConstOf answer.name)).isSome do
    throwError "expected the answer constant in the question"
  withLocalDeclD `x answer.type fun x => do
    let body := info.type.replace fun e => if e.isConstOf answer.name then some x else none
    mkLambdaFVars #[x] body

namespace UpstreamCheck

theorem coverage :
    Rebuilt.Erdos170.PerfectRuler = Erdos170.PerfectRuler := rfl
theorem domains :
    Rebuilt.Erdos170.PerfectRulersLengthN = Erdos170.PerfectRulersLengthN := rfl
theorem trivial :
    Rebuilt.Erdos170.TrivialRuler = Erdos170.TrivialRuler := rfl
theorem minimum :
    Rebuilt.Erdos170.F = Erdos170.F := rfl
theorem target :
    Rebuilt.Erdos170.Target = fcSlot% := rfl

theorem lower :
    Rebuilt.Erdos170.lower_bound = Erdos170.lower_bound := rfl
theorem upper :
    Rebuilt.Erdos170.upper_bound = Erdos170.upper_bound := rfl
theorem existing :
    Rebuilt.Erdos170.Existing = type_of% Erdos170.erdos170.existing_bounds := rfl

-- This second test deliberately retains the external hole.
theorem external_control :
    Rebuilt.Erdos170.Target Erdos170.erdos170.answer = type_of% Erdos170.erdos170 := rfl

#print target
#print axioms coverage
#print axioms domains
#print axioms trivial
#print axioms minimum
#print axioms target
#print axioms lower
#print axioms upper
#print axioms existing
#print axioms external_control
#print axioms Erdos170.erdos170.answer
#print axioms Erdos170.erdos170
#print axioms Erdos170.erdos170.existing_bounds
end UpstreamCheck
'''
(out/'OfficialCheck.lean').write_text(bridge,encoding='utf-8')
neg='''import OfficialCheck
/-! Four independent changes to the task. This file must fail at all four. -/
open scoped Topology
open Erdos170

-- Every equality below must fail at its own rfl.
theorem domain_mutation :
    (fun N => (Finset.range (N+2)).powerset.filter (PerfectRuler N))
      = PerfectRulersLengthN := rfl

theorem edge_mutation :
    (fun N (A : Finset ℕ) => ∀ k ∈ Finset.range N, ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀)
      = PerfectRuler := rfl

theorem squared_mutation :
    (fun x : ℝ => Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 (x^2)))
      = Rebuilt.Erdos170.Target := rfl

theorem subsequence_mutation :
    (fun x : ℝ => Filter.Tendsto (fun N : ℕ => F (2*N) / √(2*N:ℕ)) Filter.atTop (𝓝 x))
      = Rebuilt.Erdos170.Target := by
  unfold Rebuilt.Erdos170.Target
  with_reducible rfl
'''
(out/'AlteredCheck.lean').write_text(neg,encoding='utf-8')
