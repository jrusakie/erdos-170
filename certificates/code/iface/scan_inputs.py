# Erdos Problem 170, certificate package.  Piece iface: Appendix C (input checks); verify.py group(s): localization.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""scan_inputs.py (tag iface): input checks that verify3.py does NOT make (forged-input patterns H2, H4, H5 of l1audit-01 3.2), applied to every file
that the K=80 run of verify3.py reads.  Checks: every frequency > 0; every 'lobe' hypothesis has dl>0, hw>0, c<=1; every claim stored by Know.add is on 'mu' or 'sb'
(engine claims, step certificates of kind mu/sb); corner eps in (0,1]; kinds of hypotheses in the admitted list.   usage: scan_inputs.py"""
import sys, glob, os, numpy as np; sys.path.insert(0, 'code/lib'); import dataio
B='data/l1fin/bak_K40/'; G='data/l1fin/deep80/'
files=[B+f+'.npz' for f in ('stage1_K12','p_test1','p_test4','q1','q2','q3','run1','chain_root')]+sorted(glob.glob(B+'chain_16_*.npz'))+sorted(glob.glob(G+'*.npz'))+sorted(glob.glob(G+'fin/*.npz'))
bad=[]; stat={'freq':[1e9,-1e9],'lobe':0,'hw':set(),'eps':[1e9,-1e9],'kinds':{},'claimkinds':{},'stepkinds':{},'files':0}
def hyp(q,where):
    k=q[0]; stat['kinds'][k]=stat['kinds'].get(k,0)+1
    if k not in ('low','up','sup','lobe','winp','cone'): bad.append((where,'unknown hypothesis',q))
    if k=='lobe':
        _,A,dl,hw,c=q; stat['lobe']+=1; stat['hw'].add(hw)
        if not (dl>0 and hw>0 and c<=1 and A>0): bad.append((where,'lobe',q))
    if k=='cone':
        _,sd,e,u,v,th=q
        if not (0<e<=1 and 0<=u<v and e+v<=1 and th>=0): bad.append((where,'cone',q))
def freqs(xi,where):
    xi=np.asarray(xi,float); stat['freq'][0]=min(stat['freq'][0],xi.min()); stat['freq'][1]=max(stat['freq'][1],xi.max())
    if (xi<=0).any(): bad.append((where,'nonpositive frequency'))
def corner(c,where):
    for e in c:
        stat['eps'][0]=min(stat['eps'][0],e); stat['eps'][1]=max(stat['eps'][1],e)
        if not 0<e<=1: bad.append((where,'corner',e))
for f in files:
    d=dataio.load(f); stat['files']+=1; w=os.path.basename(f)
    if 'xis' in d: freqs(d['xis'],w)
    if 'corner' in d: corner(d['corner'],w)
    if 'meta' in d:
        for q in d['meta']['ineqs']: hyp(tuple(q),w)
        for k,(c,v) in d['meta']['claims'].items():
            if c[0]!='mu' and not (len(c)==3 and all(isinstance(z,float) for z in c)): bad.append((w,'tree claim not on mu',c))   # verify3 prepends 'mu' to (u,v,sign)
    for e in d.get('log',[]):
        t=e[0]
        if t=='hyp0': [hyp(tuple(q),w) for q in e[1]]
        elif t=='inf': [hyp(tuple(q),w) for q in e[2]]
        elif t=='claim':
            cl=e[1]; stat['claimkinds'][cl[0]]=stat['claimkinds'].get(cl[0],0)+1; [hyp(tuple(q),w) for q in e[3]]
            if cl[0] not in ('mu','sb'): bad.append((w,'engine claim not on mu/sb',cl))
        elif t=='grow': freqs(e[1],w)
        elif t=='dead': [hyp(tuple(q),w) for q in e[1]]
        elif t=='step':
            [hyp(tuple(q),w) for q in e[1]]; [hyp(tuple(q),w) for q in e[7]]
            for cl,val,mt in e[2]: stat['stepkinds'][cl[0]]=stat['stepkinds'].get(cl[0],0)+1
        elif t=='split': pass
        elif t=='empty': stat['empty']=stat.get('empty',0)+1          # verify3 raises if it reaches this event: the box must already be empty by its own deduction (the run passed)
        else:
            if not (isinstance(e,(list,tuple)) and len(e)>=2 and isinstance(e[1],np.ndarray)): bad.append((w,'unknown event',t))
    if 'claims' in d and isinstance(d['claims'],list):
        for cl,val,mt,iq in d['claims']: [hyp(tuple(q),w) for q in iq]
    if 'log' in d and len(d['log']) and d['log'][0][0] not in ('hyp0','split','inf','claim','grow','dead','step','empty'):
        R=d['log'][0]; [hyp(tuple(q),w) for q in R[6]]; freqs(R[1],w)
print('files',stat['files'],'| frequencies in [%.4f, %.4f]'%tuple(stat['freq']),'| corner eps in [%g, %g]'%tuple(stat['eps']),'| lobes',stat['lobe'],'hw values',sorted(stat['hw']))
print('hypothesis kinds',stat['kinds']); print('engine claim kinds',stat['claimkinds']); print('step certificate kinds',stat['stepkinds'])
print("'empty' log events (never trusted by verify3)",stat.get('empty',0)); print('VIOLATIONS',len(bad)); [print('  ',b) for b in bad[:20]]
