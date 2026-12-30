from guard import *
need(not list(P.iterdir()),'expected empty project')
m=S/'focus_manifest.json'
w=S/'route/wsave1.snapshot.json'
need(sha(m)==get(w)['scope']=='a5a8046a4899523016038a5f14465865c2e90971fa35f153d653a77bc4feac81' and sha(w)=='ed5d8a627e109734ae27fa4af96535c2a82036501e5c43ee5db7581916712f78','source manifest')
h=host(True)
tools={n:sha(BIN/n) for n in ('lean','lake','leanchecker','leanexport','nanoda_bin')}
v={n:sp.check_output([BIN/n,'--version'],cwd=P,env=env(),text=True).strip() for n in ('lean','lake')}
need('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in v['lean'],'Lean version')
put(E/'clean.json',dict(host=h,platform=platform.platform(),project=str(P),entries=list(P.iterdir()),tools=tools,versions=v,main=sha(m),weights=sha(w)))
f=Path('Ruler170/FocusCode.lean')
(P/f).parent.mkdir()
shutil.copyfile(S/'lean'/f,P/f)
t=get(m)['modules']['FocusCode']
need(not t['deps'] and not re.search(r'^.*\bimport\b', (P/f).read_text(),re.M),'not a leaf')
need(not (P/'.lake').exists() and len(list(P.rglob('*')))==2,'unclean')
compile_one('Ruler170.FocusCode',t['source'],[OUT],'build/Ruler170.FocusCode',h)
