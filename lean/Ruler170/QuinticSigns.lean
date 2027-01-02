module

public import Ruler170.QuinticPolynomial

/-!
# Five short polynomial identities

The numerators are in powers of the distances to the two endpoints.
The polynomial identities, including all denominators, are checked by
the ring tactic before using the signs of those distances.
-/

@[expose] public section
noncomputable section

namespace Ruler170.Quintic

def positiveForm (u v : ℝ) : ℝ :=
  (420879818620962687*v^5 +
    6487230481229235686565*u*v^4 +
    30102515335224547626870*u^2*v^3 +
    44519790340764733373130*u^3*v^2 +
    24901686988786842813435*u^4*v +
    4988355974176019537313*u^5) / 453019475235471968000

theorem positive (t : ℝ) (lo : l ≤ t) (hi : t ≤ r) :
    0 ≤ p t := by
  have eq : p t = positiveForm (t-(l)) ((r)-t) := by
    norm_num [positiveForm,p,l,r]
    ring
  have pos : 0 ≤ positiveForm (t-(l)) ((r)-t) := by
    have hu := sub_nonneg.mpr lo
    have hv := sub_nonneg.mpr hi
    unfold positiveForm
    positivity
  linarith only [eq,pos]

def smallForm (u v : ℝ) : ℝ :=
  (6249579120181379037313*v^5 +
    24762769518770764313435*u*v^4 +
    32397484664775452373130*u^2*v^3 +
    17980209659235266626870*u^3*v^2 +
    6348313011213157186565*u^4*v +
    1261644025823980462687*u^5) / 453019475235471968000

theorem small (t : ℝ) (lo : l ≤ t) (hi : t ≤ r) :
    p t ≤ 2 := by
  have eq : 2 - p t = smallForm (t-(l)) ((r)-t) := by
    norm_num [smallForm,p,l,r]
    ring
  have pos : 0 ≤ smallForm (t-(l)) ((r)-t) := by
    have hu := sub_nonneg.mpr lo
    have hv := sub_nonneg.mpr hi
    unfold smallForm
    positivity
  linarith only [eq,pos]

set_option maxHeartbeats 2400000

def left_boundForm (u v : ℝ) : ℝ :=
  (3887646627851966668251571624282182287214274490536*v^11 +
    39696047197539662523893879758169401038629152963844*u*v^10 +
    182259189286399393959387016802800412644532215854400*u^2*v^9 +
    495520340893943312911357885330366390709516766024930*u^3*v^8 +
    883452719635805002605951059457671624641383610051080*u^4*v^7 +
    1079291968313779702910677907493721748616774421998828*u^5*v^6 +
    915036941341202568139776144806621230795022152923024*u^6*v^5 +
    531637858938675573113829692289465434760394821799440*u^7*v^4 +
    202607361477557011116116809986628805815795676505600*u^8*v^3 +
    45751641716689383424466712351178191228310669707520*u^9*v^2 +
    4657083124417334023982509758172086388942789868672*u^10*v +
    3084432651923694838269485912496937759967610991*u^11) / 26823064469177492839835054684310708000000

theorem left_bound (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ l) :
    level ≤ left t := by
  have eq : left t - level = left_boundForm (t-(0)) ((l)-t) := by
    norm_num [left_boundForm,left,H,V,mono,p,b1,b2,b3,b4,level,l,r,w]
    ring
  have pos : 0 ≤ left_boundForm (t-(0)) ((l)-t) := by
    have hu := sub_nonneg.mpr lo
    have hv := sub_nonneg.mpr hi
    unfold left_boundForm
    positivity
  linarith only [eq,pos]

def middle_boundForm (u v : ℝ) : ℝ :=
  (621943000853277226135939058928133965709658713*v^11 +
    22654053987423652118954154694745408889615602*u*v^10 +
    45555712329944610754088701231519367378306709340*u^2*v^9 +
    243256169126257001399488691471203579146438243960*u^3*v^8 +
    480275802957483405259594743871291818146449562640*u^4*v^7 +
    437239456088019124792120817415074272284726872304*u^5*v^6 +
    168201274662427762051256188731385747784099333076*u^6*v^5 +
    17653516547375155153622078535318811527504600000*u^7*v^4 +
    18514152069912490389956541279255714881111867310*u^8*v^3 +
    20508605046760171269727156462330269579056838460*u^9*v^2 +
    6031006886915161148139812950328581090463862308*u^10*v +
    522242411748301690345696451875000000000000000*u^11) / 1594571958176180425394256894919525867132000000

theorem middle_bound (t : ℝ) (lo : l ≤ t) (hi : t ≤ r-l) :
    level ≤ a*p t + middle t := by
  have eq : a*p t + middle t - level = middle_boundForm (t-(l)) ((r-l)-t) := by
    norm_num [middle_boundForm,middle,a,H,V,mono,p,b1,b2,b3,b4,level,l,r,w]
    ring
  have pos : 0 ≤ middle_boundForm (t-(l)) ((r-l)-t) := by
    have hu := sub_nonneg.mpr lo
    have hv := sub_nonneg.mpr hi
    unfold middle_boundForm
    positivity
  linarith only [eq,pos]

def right_boundForm (u v : ℝ) : ℝ :=
  (75962532617934791323010393*v^6 +
    442931642579735630927215446*u*v^5 +
    917361464877058019878179975*u^2*v^4 +
    665508590160145956743467540*u^3*v^3 +
    46490723220875481528235995*u^4*v^2 +
    30249572259209009130356466*u^5*v +
    101947841869384208032580000*u^6) / 5282324684992096020000000

theorem right_bound (t : ℝ) (lo : r-l ≤ t) (hi : t ≤ r) :
    level ≤ a*p t + right t := by
  have eq : a*p t + right t - level = right_boundForm (t-(r-l)) ((r)-t) := by
    norm_num [right_boundForm,right,a,V,mono,p,level,l,r,w]
    ring
  have pos : 0 ≤ right_boundForm (t-(r-l)) ((r)-t) := by
    have hu := sub_nonneg.mpr lo
    have hv := sub_nonneg.mpr hi
    unfold right_boundForm
    positivity
  linarith only [eq,pos]

theorem last_bound : level ≤ a*w := by norm_num [level,a,w]

end Ruler170.Quintic
#print axioms Ruler170.Quintic.middle_bound
