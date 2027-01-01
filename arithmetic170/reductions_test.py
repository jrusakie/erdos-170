"""Small exact checks of reduction order, quadrature and interval conversion."""
from pathlib import Path
import math,sys,random
import numpy as np
from flint import arb,ctx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'certificates'/'code'/'refaudit'))
import reductions as rb
ctx.prec=220
rng=random.Random(30421)
for n in [1,2,7,125,261,5300]:
 a=np.array([rng.random()*2-1 for _ in range(n)])
 for m in [1,3,6,155]:
  b=np.array([rng.random()*2-1 for _ in range(m)])
  t=rb.convolve(a,b)
  for start in [0,n-1,n+m-1,2998]:
   expected=[]
   obs=rb.convolve(a,b,start,n+m+2)
   for idx in range(start,len(obs)+start):
    s=0.
    for i in range(max(0,idx-m+1),min(idx+1,n)):s+=float(a[i])*float(b[idx-i])
    expected.append(s)
   assert np.array_equal(obs,np.array(expected))
   if start==0:assert np.array_equal(t,obs[:len(t)])
for n in [1,2,7,300]:
 a=np.array([rng.random()*2-1 for _ in range(n)])
 b=np.zeros((n,7))
 for i in range(n):
  for j in range(7):b[i,j]=rng.random()*2-1
 p=[sum([float(a[i])*float(b[i,j]) for i in range(n)],0.) for j in range(7)]
 for j in range(7):
  s=0.
  for i in range(n):s+=float(a[i])*float(b[i,j])
  assert rb.vm(a,b)[j]==s
 h=rb.length(a,b[:,0])
 assert np.all(np.abs(h-np.hypot(a,b[:,0]))<=2e-15)
assert rb.nearest('acos',-1)==math.pi
assert rb.nearest('atan2',0.,-1.)==math.pi
assert rb.nearest('hypot',3.,4.)==5.
for x in [arb(1),arb('1 +/- 1e-14'),arb('-1.2356745 +/- 1e-25'),arb(0)]:
 c,r=rb.centred(x)
 assert arb(c)-arb(r)<x<arb(c)+arb(r)
y=arb('1 +/- 1e-11')
assert not arb(float(y.upper()),float(y.rad())).contains(y)
for c in [100,120,358,34168]:
 x={100:1e-2,120:.0055}.get(c,5*c**-1.5)
 est=rb.envelope_weight(c,x)
 assert est.contains(arb(x)) and abs(est-arb(x))<abs(est)*arb('1e-14')
z=np.arange(-4000.,4001.)
x,w=rb.f.nodes(3)
a,b=rb.proposal(z,x,w,rb.cosh(x),rb.sinh(x))
assert (abs(a-np.cos(np.outer(z,x))@(w*np.cosh(x)))<2e-15).all()
assert (abs(b-np.sin(np.outer(z,x))@(w*np.sinh(x)))<2e-15).all()
print("passed")
