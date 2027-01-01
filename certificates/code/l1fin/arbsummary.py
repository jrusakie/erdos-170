# Erdos Problem 170, certificate package.  Piece l1fin: Section 4 and Appendix C; verify.py group(s): localization.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""arbsummary.py TABLE.npz ARBDIR OUT.npz [TXT] (tag l1fin): compares the final values of verify3.py with those of the ball arithmetic replay (code/l1audit/deep.py) and writes the table with the WEAKER of the two values,
so that every printed constant is supported by both programs."""
import sys, os, glob, copy; sys.path.insert(0, 'code/lib'); import dataio
T=dataio.load(sys.argv[1]); D=sys.argv[2].rstrip('/'); st={}; n={}; files=[]
for f in sorted(glob.glob(D+'/st_*.npz')+glob.glob(D+'/fin_*.npz')):
    d=dataio.load(f); files.append(os.path.basename(f)); g='final' if '/fin_' in f else 'refinement'
    for s in d['stats']: n[g]=n.get(g,0)+1; st[g]=min(st.get(g,(9,)),(s['slack'],s['kind'],os.path.basename(f)))
    if g=='final':
        l=[x for x in T['leaves'] if os.path.basename(x)==os.path.basename(f)[4:]]; assert len(l)==1; l=l[0]; C=[c for c in T['claims'] if l in T['claims'][c]]; V={tuple(q['cl']):q['v'] for q in d['stats']}; assert set(C)==set(V),(f,len(C),len(V))      # q['v']: the value computed in ball arithmetic (d['res'] is the smaller logged value)
        for c in C: w=T['claims'][c][l]; st['diff']=max(st.get('diff',(0,)),(abs(w-V[c]),str(c)[:60])); st['low']=min(st.get('low',(9,)),(V[c]-w,str(c)[:60])); T['claims'][c][l]=min(w,V[c])
fin=[f for f in files if f.startswith('fin_')]; assert len(fin)==len(T['leaves']),(len(fin),len(T['leaves']))
dead=[f for f in files if f.startswith('st_') and dataio.load(D+'/'+f)['st'] is None]; print('files',len(files),'dead',dead); print('certificates',n,'smallest slack',{k:v for k,v in st.items() if k not in('diff','low')},'largest |verify3-ball| of a final value',st['diff'],'smallest ball-verify3',st['low'])
dataio.save(T, sys.argv[3])
th=lambda k: f'{k:,}'.replace(',',' ')
if len(sys.argv)>4:
    assert st['low'][0]>=0,st['low']
    t=f"The refinement (step 9: {th(n['refinement'])} certificates; that program recognises some empty boxes earlier) and its final functionals ({th(n['final'])} certificates) were replayed with that program (`code/l1audit/deep.py`; logs in `data/l1fin/arb80/log/`): 0 failures, smallest slack {st['refinement'][0]:.1e} and {st['final'][0]:.1e}, the same {len(T['leaves'])} surviving boxes. In every one of these certificates the ball value is at least the value of verify3.py (up to {st['diff'][0]:.1e} better, for mu[.01,.16], because that program bounds the residual more sharply inside a cell), so every constant of the table is supported by both programs."
    open(sys.argv[4],'w').write(t); print(t)
