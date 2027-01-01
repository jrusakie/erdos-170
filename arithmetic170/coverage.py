"""Independent exact checks on the full mesh and on displayed inequalities."""
from fractions import Fraction as Q
from pathlib import Path
import math,sys,re,hashlib,json
if not __debug__:raise RuntimeError('Assertions required')
def dy(pair):
    m,e=pair
    assert type(m)==type(e)==int and -4096<e<4096
    return Q(m)*Q(2)**e
def outward(q,d,up):
    den=10**d
    return Q(math.ceil(q*den) if up else math.floor(q*den),den)
def inv(r,a):
    assert re.fullmatch('[a-f0-9]{64}',r['witness'])
    e,s,t,f,mi,k,tau,tot,K=[dy(r[n]) for n in ('defect','nMX','nM','nX','nMi','k','tau','total','K')]
    assert 0<e<Q('0.01') and min(s,t,f,mi,k,tau,tot,K)>0
    # mi, k, K were exported as three *parallel* upper endpoints after
    # evaluating the formulas. The rounded export of mi was never the
    # input of k. Form the exact expressions first and check all three.
    beta=s+t*f*e/(1-e)
    assert beta<=mi
    base=(1+beta)/a
    assert base<=k and tau<=tot and k*tot<1
    assert base/(1-base*tot)<=K,(r.get('b'),r.get('transpose'),float(base/(1-base*tot)-K))
    return e
def evaluate(tree):
    total=0; nodes={}; li={}; mins=[]; am=[];hm=[];defects=[];windows=[]
    B0=Q('0.0880');B1=Q('0.1925');delta=Q('0.0001');step=2*delta*Q(98,100)
    N=math.ceil((B1-B0)/step)
    assert N==534
    for part in (0,1):
        a,b=part*N//2,min(N,(part+1)*N//2+1)
        log=(tree/f'data/refaudit/cover_{part}.log').read_text().splitlines()
        data=[json.loads(line) for line in (tree/f'cert_details/cover_{part}.jsonl').read_text().splitlines()]
        size=b-a+1
        assert len(log)==size+1 and len(data)==3*size
        prev=None;local=[]
        for i,j in enumerate(range(a,b+1)):
            inv1,inv2,u=data[3*i:3*i+3]
            assert u['kind']=='window' and u['j']==j
            assert Q(u['b'])==B0+j*step and Q(u['d'])==delta
            assert Q(u['a'])>0 and re.fullmatch('[a-f0-9]{64}',u['witness'])
            for tr,r in enumerate([inv1,inv2]):
                assert (r['kind'],r['n'],r['b'],r['transpose'],r['bits'])==('inverse',260,u['b'],tr,80)
                defects.append(inv(r,Q(u['a'])))
            assert u['K']==inv1['K']
            c,K,da,rH,ru,ra,g=[dy(u[k]) for k in ('c','K','da','rH','ru','raB','gamma')]
            assert min(c,K,da,rH,ru,ra,g)>0 and c>Q('0.5454')
            row=log[i].split()
            assert len(row)==10 and row[0].startswith('b=') and Q(row[0][2:])==Q(u['b'])
            for idx,key,q,d,up in [(5,'c>=',c,15,False),(6,'K<=',K,15,True),(7,'da>=',da,18,False),(8,'rH<=',rH,18,True)]:
                assert row[idx].startswith(key) and Q(row[idx][len(key):])==outward(q,d,up)
            if prev is None:
                assert row[-1]=='first' and u['edge'] is None
            else:
                edge=u['edge']
                assert row[-1]=='glued' and edge['previous']==prev['b']
                assert Q(prev['b'])+delta>=Q(u['b'])-delta
                assert abs(Q(prev['a'])-Q(u['a']))<=dy(edge['da'])
                a_left=ru-dy(prev['raB'])-dy(edge['da'])
                h_left=ru-dy(prev['rH'])-dy(edge['dh'])-10*delta
                assert a_left>0 and h_left>0 and dy(edge['amargin'])>0 and dy(edge['hmargin'])>0
                am.append(a_left);hm.append(h_left)
                if j in li:assert li[j]==edge
                li[j]=edge
            simple=[inv1,inv2,{k:v for k,v in u.items() if k!='edge'}]
            if j in nodes:assert nodes[j]==simple
            nodes[j]=simple
            total+=1; local.append(c); prev=u
        m=re.fullmatch(r'DONE part (\d+) windows (\d+) min c ([\d.]+) time ([\d.]+)',log[-1])
        assert m and int(m[1])==part and int(m[2])==size and Q(m[3])==outward(min(local),18,False)
        mins.append(min(local));windows.append(size)
    assert total==537 and len(defects)==1074 and windows==[269,268]
    assert set(nodes)==set(range(535)) and set(li)==set(range(1,535))
    assert len(am)==len(hm)==535 and B0+step*N+delta>=B1 and 2*delta-step>0
    return dict(records=total,parts=windows,centres=len(nodes),adjacent_pairs=len(li),link_tests=len(hm),
                shared_centres=[267,268],range=[str(B0),str(B1)],overlap=str(2*delta-step),
                matrices=len(defects),bound_by_part=list(map(str,mins)),min_c=str(min(mins)),
                max_defect=str(max(defects)),min_margin_a=str(min(am)),min_margin_h=str(min(hm)))
