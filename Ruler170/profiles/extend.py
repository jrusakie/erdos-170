"""Assemble the weak-limit extension using existing proofs from the 4.36 port.

The additional files are built separately. Never edit the checked base assembly.
"""
import os,sys,hashlib,time,re,subprocess
from pathlib import Path
src=Path(__file__).resolve().parent
sys.path.insert(0,str(src.parent/'checks'))
from port import once
from recover import sha,need
def read(p):return p.read_text(encoding="utf-8")
def part(s,a,b):
    need(s.count(a)==1,'source marker '+a)
    i=s.index(a)
    return s[i:s.index(b,i+len(a))].rstrip()
def splice(name,s,original):
    get=lambda m: read(original/Path(*m.split('.')).with_suffix('.lean'))
    # Anchor every reused piece of the anonymous proofs in the verified solution.
    if name=='Folding':
        a=part(get('SparseRulers.Fold'),'private theorem fold_counts','end SparseRulers.Cylinder')
        a=a.replace('fold_counts','tracked_counts')
        a=once(a,'(hv : 0 < v) : ∃ S','(hv : 0 < v) (hhC : C.Tracked n q B) : ∃ S')
        a=once(a,'S.length = C.length*v*h ∧','S.Tracked n q B ∧ S.length = C.length*v*h ∧')
        a=once(a,'  },rfl,','  },?_,rfl,')
        a=once(a,'  · have h1 : old.card','  · exact hhC.spread P hv _ rfl rfl\n  · have h1 : old.card')
        a=once(a,'theorem fold [','theorem fold_tracked [')
        a=once(a,'(hε : 0 < ε) :','(hε : 0 < ε) (hhC : C.Tracked n q B) :')
        a=once(a,'2*C.length ≤ S.length ∧','S.Tracked n q B ∧ 2*C.length ≤ S.length ∧')
        a=once(a,'⟨S,hL,hmarks,hexc⟩ := tracked_counts C P hv','⟨S,hS,hL,hmarks,hexc⟩ := tracked_counts C P hv hhC')
        a=once(a,'refine ⟨S,?_,?_,?_⟩','refine ⟨S,hS,?_,?_,?_⟩')
        s=once(s,'-- INSERT FOLD',a)
        a=part(get('SparseRulers.Reduce'),'def ReducibleTags','def splitVector')
        a+= '\n\n'+part(get('SparseRulers.Reduce'),'private theorem vector (','/-- The total terminal')
        a=a.replace('Type*','Type').replace('ReducibleTags','Trackable n q B')
        a=once(a,'def Trackable n q B','def Trackable (n q : ℕ) (B : Finset ℕ)')
        a=once(a,'0 < ε → ∃ S : Cylinder (ZMod 1), C.length',
             '0 < ε → C.Tracked n q B → ∃ S : Cylinder (ZMod 1), S.Tracked n q B ∧ C.length')
        a=a.replace('intro C ε hε','intro C ε hε hC')
        a=a.replace('change_group','track_change').replace('add_coordinate','track_one').replace('trivial_group','track_end')
        a=once(a,'h (C.relabel e) ε hε','h (C.relabel e) ε hε (hC.relabel e)')
        a=once(a,'⟨T,hL,hM,hE⟩ := fold C (ε/2) (by positivity)','⟨T,hT,hL,hM,hE⟩ := fold_tracked C (ε/2) (by positivity) hC')
        a=once(a,"⟨S,hL',hM',hE'⟩ := ih T (ε/2) (by positivity)","⟨S,hS,hL',hM',hE'⟩ := ih T (ε/2) (by positivity) hT")
        a=once(a,'refine ⟨S, by omega','refine ⟨S,hS, by omega')
        a=once(a,'refine ⟨S,le_rfl','refine ⟨S,hC.relabel _,le_rfl')
        a=once(a,'private theorem vector (q : ℕ) [NeZero q] (n : ℕ) : Trackable n q B (Fin n → ZMod q) := by\n  induction n with',
             'private theorem tr_vec (p m : ℕ) [NeZero p] : Trackable n q B (Fin m → ZMod p) := by\n  induction m with')
        a=once(a,'splitVector q n','splitVector p n')
        a=a[:a.index('/-- Fold the coordinates')]
        a+='''theorem tracked_vector {t : ℕ} [NeZero q] (C : Cylinder (Fin t → ZMod q))
    (ε : ℝ) (hε : 0 < ε) (hC : C.Tracked n q B) :
    ∃ S : Cylinder (ZMod 1), S.Tracked n q B ∧ C.length ≤ S.length ∧
      S.mass ≤ C.mass + ε ∧ S.loss ≤ C.loss + 2/(C.length : ℝ) + ε :=
  tr_vec q t C ε hε hC'''
        s=once(s,'-- INSERT REDUCE',a)
    if name=='Finishing':
        a=part(get('SparseRulers.Repair'),'private theorem repair_counts','/-- A strict squared-cost margin')
        a=a.replace('repair_counts','retain_counts')
        a=once(a,'(hv : C.length < v) :','(hv : C.length < v) (hC : C.Tracked n q B) :')
        a=once(a,'∃ A : Finset ℕ, IsRuler (C.length*v-1)','∃ A : Finset ℕ, Retains (C.length*v) A n q B ∧ IsRuler (C.length*v-1)')
        a=once(a,'  refine ⟨A, ⟨?_,?_⟩, s,?_,?_⟩','''  have keep : Retains (C.length*v) A n q B :=
    hC.retain P hv0 A (fun x hx u hu ↦ hbody (mem_image.mpr ⟨x,hx,rfl⟩) hu)
  refine ⟨A,keep, ⟨?_,?_⟩, s,?_,?_⟩''')
        a=once(a,'theorem repair_bound','theorem repair_track')
        a=once(a,'(hγ : 0 < γ) (L : ℕ) :','(hγ : 0 < γ) (L : ℕ) (hC : C.Tracked n q B) :')
        a=once(a,'∃ A : Finset ℕ, IsRuler N A','∃ A : Finset ℕ, Retains (N+1) A n q B ∧ IsRuler N A')
        a=once(a,'⟨A, hA, s, hcard, hs⟩ := retain_counts C P hvC','⟨A, keep, hA, s, hcard, hs⟩ := retain_counts C P hvC hC')
        a=once(a,'by omega, A, hA, ?_','by omega, A, by rw [Nat.sub_add_cancel (by omega : 1 ≤ C.length*v)]; exact keep, hA, ?_')
        s=once(s,'-- INSERT REPAIR',a)
    if name=='Fibres':
        a=part(get('ProjectedCylinder'),'theorem project_matchings','end SparseRulers.Projection')
        a='set_option maxHeartbeats 850000 in\n'+a
        a=once(a,'theorem project_matchings','theorem tracked_matchings')
        a=once(a,'C.length = n ∧','C.length = n ∧ C.Tracked n q B ∧')
        a=once(a,'  let labels (b : B)', '''  have hcard : q^h ≤ (univ : Finset G).card := by
    rw [card_univ,cardG]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [t]; omega)
  obtain ⟨spare,_,hspare⟩ := exists_subset_card_eq hcard
  let labels (b : B)''')
        a=once(a,'(fibre b : Set G).toFinset else ∅','(fibre b : Set G).toFinset else spare')
        f=part(a,'    have hlabels (b : B)','    have hc : marks.card')
        f=f.replace('≤ q^h','= q^h').replace('simp [labels, inj]','simp [labels, inj, hspare]')
        v=part(a,'    have hv : (n : ℝ)','    change marks.card')
        a=a[:a.index('  refine ⟨t, C.relabel')]+'\n'.join(l[2:] for l in (f+'\n'+v).splitlines())+'''
  have eq : C.Tracked n q B :=
    start_tracking (h := h) (by linarith : 0 < (q:ℝ)) C rfl labels hlabels rfl hv
  refine ⟨t, C.relabel repr.toAddEquiv, rfl, eq.relabel _, ?_, ?_⟩
  · rw [Cylinder.relabel_mass]
    have hc : marks.card ≤ B.card*q^h := by
      apply card_biUnion_le.trans
      simp [hlabels]
'''+a[a.index('    change marks.card'):]
        s=once(s,'-- INSERT PROJECT',a)
    if name=='Windows':
        a=part(get('MeasureGrid'),'theorem window_masses','end MeasureGrid')
        a=once(a,'theorem window_masses','theorem explicit_windows')
        a=once(a,'∃ w : ℕ → ℝ,','∃ w : ℕ → ℝ, (∀ i, w i = μ.real (window k t i)) ∧')
        a=once(a,'refine ⟨w, fun i','refine ⟨w, fun _ ↦ rfl, fun i')
        s=once(s,'-- INSERT WEIGHTS',a)
    if name=='Observed':
        t=get('Transfer')
        a=part(t,'  have hD2 :','  obtain ⟨B, hB, J, hJ, hc, edges')
        a=a[:a.index('  let K :=')]+a[a.index('  let R :='):]
        a=a.replace('K*R/s','(R+U.card*M)/s^2')
        a=once(a,'⟨w, hw, hmass, hcorr⟩ := MeasureGrid.window_masses',
            '⟨w, hwdef, hw, hmass, hcorr⟩ := MeasureGrid.explicit_windows')
        a+='\n'+part(t,'  have hcost :','  have hsmall :')
        b=part(t,'  have hgoodCard :','  apply rulers_of_matchings hn0')
        b=once(b,'≤ s+s :=','≤ s^2+s :=')
        s=once(once(s,'  -- INSERT GRID',a),'  -- INSERT FRACTION',b)
    if name=='Zoom':
        a=part(get('AllSpans'),'private theorem lift_and_cap','noncomputable def seedCosts')
        a=once(a,'theorem lift_and_cap','theorem zoom_and_cap')
        a=once(a,'    F N ≤ A.card*P.points.card', '''    ∃ B, IsRuler N B ∧ (∀ i ∈ A, ∀ x ∈ P.points, i*b+x.val ∈ B) ∧
        B.card ≤ A.card*P.points.card''')
        a=once(a,'  apply (F_le_card hN hB).trans',
              '  refine ⟨B,hB,fun _ hi _ hx ↦ mem_body hi hx,?_⟩')
        a=once(a,'eventually_product','eventually_zoom')
        a=once(a,'(F N : ℝ) / Real.sqrt N ≤ (A.card+7) / Real.sqrt s',
              '∃ B, Zoom s N A B')
        a=once(a,'((s+1)^2))] with N hN','((s+1)^2)),eventually_ge_atTop (2*(s+1)^2)] with N hN hbig')
        a=once(a,'  have hcount : (F N:ℝ)', '''  have hbb : 2*(s+1) ≤ X :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hbig])
  have hbs' : (s:ℝ)+1 ≤ b := by
    have hh : 2*((s:ℝ)+1) ≤ X := by exact_mod_cast hbb
    have he : η ≤ 1 := by nlinarith only [hη₁,mul_nonneg hsR.le hη.le]
    nlinarith only [hh,hXb,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) b)]
  have hu : N ≤ (s+3)*b := by
    rw [Nat.cast_sub ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hfit),Nat.cast_mul] at htail
    exact_mod_cast (show (N:ℝ) ≤ ((s:ℝ)+3)*b by nlinarith only [hbs',htail])
  obtain ⟨B,hB,hm,hc⟩ := zoom_and_cap hs hfit A hA P
  refine ⟨B,hB,?_,b,hb,hfit,hu,P,hm⟩
  have hcount : (B.card:ℝ)''')
        a=once(a,'exact_mod_cast lift_and_cap hs hfit A hA P','exact_mod_cast hc')
        s=once(s,'-- INSERT ZOOM',a)
    if name=='IndependentDigits':
        # Reuse only the arithmetic derivations of this study. Supply new inputs.
        a=part(get('Ruler170.Bounds'),'theorem cut_bounds','end Ruler170')
        a=once(a,'obtain ⟨hz,hl,hu⟩ := IntegerSeries.coefficient_bounds ht',
           'have hz := positive_coefficient ht\n  have hl := grid_lower ht\n  have hu := grid_upper ht')
        a+='\n\n'+part(get('Ruler170.Digits'),'theorem rounded','theorem step')
        a=a.replace('rulerConstant','C')
        s=once(s,'-- INSERT NUMERATORS',a)
    return s
def build(work,out,lean,targets,dev=False,prebuilt=frozenset()):
    work,out,lean=work.resolve(),out.resolve(),lean.resolve()
    lib=out/'lib'
    logs=out/'logs'
    old=work/'solution'
    if not (dev or prebuilt):need(not lib.exists(),'use a clean output directory')
    ordered={}
    def request(name):
        if name in ordered:return
        f=src/(name+'.lean')
        if not f.exists():f=src/(name+'.lean.in')
        s=splice(name,read(f),old/'src')
        need('INSERT' not in s and not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',s),
             'incomplete '+name)
        deps=re.findall(r'^(?:public )?import (?:all )?Profiles\.(\w+)$',s,flags=re.M)
        for d in deps:request(d)
        rel=Path('Profiles',name+'.lean')
        dest=out/'src'/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if name in prebuilt:
            need(dest.is_file() and dest.read_bytes()==s.encode(),'prebuilt source drift '+name)
        elif not dest.exists() or dest.read_bytes()!=s.encode():dest.write_bytes(s.encode())
        ordered[name]=(rel,deps)
    for name in targets or ['Phases']:request(name)
    need(set(prebuilt).issubset(ordered),'missing dependency on earlier stage')
    logs.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(lib),str(old/'lib'),os.environ['LEAN_PATH']]),
             LEAN_NUM_THREADS='1',LEAN_ABORT_ON_PANIC='1')
    ver=subprocess.check_output([lean,'--version'],text=True,env=env)
    need('version 4.36.0' in ver and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in ver,'wrong Lean')
    keys={}
    for name,(rel,deps) in ordered.items():
        dest=lib/rel.with_suffix('.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        stamp=logs/(name+'.sum')
        log=logs/(name+'.log')
        keys[name]=sha((out/'src'/rel).read_bytes()+ver.encode()+''.join(keys[d] for d in deps).encode())
        if (dev or name in prebuilt) and dest.exists() and log.exists() and stamp.exists() and read(stamp)==keys[name]:
            continue
        need(name not in prebuilt,'inconsistent earlier stage '+name)
        stamp.write_text('pending')
        start=time.monotonic()
        with log.open('wb') as l:
            r=subprocess.run([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                '-o',dest,rel],cwd=out/'src',env=env,stdout=l,stderr=subprocess.STDOUT,timeout=180)
        text=read(log)
        if r.returncode or re.search(r'PANIC|sorryAx|declaration uses .sorry.|error[:(]|uncaught exception',text):
            print('FAIL',name,'exit',r.returncode,'errors',text.count('error:')+text.count('error('),flush=True)
            sys.exit(1)
        need(dest.exists() and dest.stat().st_size>0,'output '+name)
        stamp.write_text(keys[name])
        print('BUILT',name,round(time.monotonic()-start,1),'s',text.count('warning:'),'warnings',flush=True)
    print('PROFILE BUILD PASS',len(ordered),flush=True)
    return ordered
if __name__=='__main__':
    args=sys.argv[4:]
    build(*map(Path,sys.argv[1:4]),[x for x in args if x!='--dev'],'--dev' in args)
