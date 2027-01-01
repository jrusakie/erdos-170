#!/usr/bin/env python3
"""Read the printed intervals and check the arithmetic from the Lean bound.

No floating-point evaluation is used. Agreement of 100-place literals is
a transcription check. Their truth requires the fine enclosure separately.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import re

HEADLINES=[('1.5610178211032992034381358678503554035819193','3.2e-43'),
           ('2.43677663780209183593473984689836487345132','1.3e-42')]

def need(condition,reason):
    if not condition:
        raise ValueError(reason)

def once(pattern,text):
    matches=re.findall(pattern,text,flags=re.MULTILINE)
    need(len(matches)==1,'missing or ambiguous decimal input')
    return matches[0]

def trunc(bound,places):
    integer=bound.numerator*10**places//bound.denominator
    return str(integer//10**places)+'.'+str(integer%10**places).zfill(places)

def contained(lower,upper,decimal):
    p=len(decimal.split('.')[1])
    need(Q(decimal)<lower<=upper<Q(decimal)+Q(1,10**p),'decimal cell')

def reject(label,fn,reason):
    try:
        fn()
    except ValueError as exc:
        need(str(exc)==reason,'unexpected reason')
        return label
    raise ValueError('mutation accepted')

def verify(project,sections):
    recorded={}
    def read(base,name):
        text=(base/name).read_bytes()
        recorded[name]=hashlib.sha256(text).hexdigest()
        return text.decode('utf-8')
    data=read(project/'Ruler170','RapidAmount.lean')
    fine=read(project/'Ruler170','Hundred.lean')
    num=once(r'^def amount : ℚ := \(([0-9]+) : ℚ\) / 10\^75$',data)
    error=once(r'^theorem amount_error : \|\(amount:ℝ\)-answer\| ≤ ([0-9.e\-]+) :=$',data)
    need(error=='4.14e-75','formal radius')
    a=Q(int(num),10**75)
    d=Q(error)
    lo,hi=a-d,a+d
    need(lo>0 and d<Q(1,2**247),'positive enclosure and 247-bit accuracy')
    txt=read(sections,'11-digits.tex')
    line=read(sections,'03-reference.tex')
    block=once(r'(?s)\\begin\{align\*\}\s*M_\{100\}=\{\}&(.*?)\\end\{align\*\}',txt)
    rows=block.split('S_{100}={}&')
    need(len(rows)==2,'decimal table')
    numbers=[]
    for row in rows:
        row=row.strip().rstrip(',').strip()
        row=re.sub(r'\\\\(?:\[3pt\])?', '',row)
        row=row.replace(r'\,','')
        row=re.sub(r'&\\phantom\{[12]\.\}','',row)
        row=re.sub(r'[,\s]','',row)
        need(re.fullmatch(r'[12]\.[0-9]{100}',row),'printed decimal format')
        numbers.append(row)
    summary={}
    controls=[]
    for power,(name,digits,(center,radius)) in enumerate(zip(('mass100','square100'),numbers,HEADLINES,strict=True),1):
        printed=once(r'^def '+name+r' : ℝ := ([12]\.[0-9]{100})$',fine)
        need(printed==digits,'100-place transcription '+name)
        l,r=lo**power,hi**power
        accepted=trunc(l,73)
        contained(l,r,accepted)
        need(digits.startswith(accepted),'first 73 decimal places')
        need(trunc(l,74)!=trunc(r,74),'unjustified extended precision')
        extra=digits[:76]
        controls.append(reject(name+' at 74 places',lambda:contained(l,r,extra),'decimal cell'))
        bound=max(abs(l-Q(center)),abs(r-Q(center)))
        need(bound<Q(radius),'headline enclosure')
        z,e=radius.split('e')
        display=center+'}<'+z+r'\cdot10^{'+e+'}'
        need(line.replace('&','').count(display)==1,'headline transcription '+name)
        summary[name]=dict(lower=str(l),upper=str(r),deduced_prefix=accepted,
                           bounds_at_74=[trunc(l,74),trunc(r,74)],
                           headline_center=center,headline_strict_radius=radius,
                           maximum_deviation=str(bound),transcription_only=digits)
    need('def mid103 : ℝ := mass100 + 3.72e-101' in fine,'fine center')
    center=Q(numbers[0])+Q('3.72e-101')
    l,r=center-2*Q('1e-104'),center+2*Q('1e-104')
    need(lo<l<r<hi,'compatibility of enclosures')
    contained(l,r,numbers[0])
    contained(l*l,r*r,numbers[1])
    return dict(premise='Ruler170.Rapid.amount_error',amount_numerator=num,
                amount_denominator='10^75',radius=error,derived_places=73,
                claims=summary,controls=controls,files_sha256=recorded,
                hundred_places='literal agreement and arithmetic implication only')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',required=True,type=Path)
    parser.add_argument('--sections',required=True,type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(args.project,args.sections),sort_keys=True,indent=2))

if __name__=='__main__':
    main()
