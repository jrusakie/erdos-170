#!/usr/bin/env python3
"""Read an immutable source tree, including its non-Lean inputs.

Git's tree id is computed from bytes and mode bits without writing an
object database. Outside a checkout this is a prospective tree id only.
The source manifest is always read again after the verification run.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha1,sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys

KIT = Path(__file__).resolve().parents[1]
COMMIT = re.compile('[0-9a-f]{40}')
LIB = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
OFFICIAL = '83ca60294fa3816776acae87b8ac55fac32a64d499747fe3e9e59519e615c011'
UPSTREAM = '5f2098d5aa4410777edbbc2d49b5b8671eec7835'
NANODA = '7aa17cf6d5aca6a298db935f5a317076db2d1e25'
LOCK = 'b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2'
SITELINK = 'https://github.com/jrusakie/erdos-170'
OLD = 'c15fa7e7dda2da1ad4c680d6236b9d93a62da6ac'
OLD_TREE = '40bc742935203f19b3b448f053d61a6fbd55c071'


def need(condition,message):
    if not condition:
        raise ValueError(message)


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds').replace('+00:00','Z')


def enc(data):
    return json.dumps(data,ensure_ascii=True,sort_keys=True,allow_nan=False,indent=2)+'\n'


def save(p, data):
    with p.open('x',encoding='utf-8',newline='\n') as f:
        f.write(data if isinstance(data,str) else enc(data))


def digest(p):
    with p.open('rb') as f:
        h=sha256()
        for block in iter(lambda:f.read(1<<20),b''):
            h.update(block)
    return h.hexdigest()


def git(p,*args):
    return subprocess.check_output(['git','-C',str(p),*args],text=True,
            env={**os.environ,'GIT_OPTIONAL_LOCKS':'0','GIT_TERMINAL_PROMPT':'0'}).strip()


def object_id(kind,raw):
    return sha1(kind+b' '+str(len(raw)).encode('ascii')+b'\0'+raw).digest()


def source_files(root,built=False):
    """The only outputs admitted inside a built source tree are generated Lean inputs and .lake."""
    files={}
    def walk(directory):
        entries=[]
        for p in directory.iterdir():
            rel=p.relative_to(root).as_posix()
            if rel=='.git':
                continue
            need(not p.is_symlink(),'symbolic link '+rel)
            if built and rel in ('lean/.lake','lean/recovered','Short170/.lake'):
                continue
            need(p.name not in ('.git','.lake','.DS_Store','__pycache__') and
                 all(x not in rel for x in ('\n','\r','\\','\0')),'unexpected path '+rel)
            if p.is_dir():
                mode,name,oid=b'40000',p.name.encode(),walk(p)
                key=name+b'/'
            else:
                need(p.is_file(),'nonregular file '+rel)
                need(not re.search(r'\.(?:olean(?:\..*)?|ilean|pyc|o|ir|dylib|so|a|trace)$',p.name),
                     'compiled file '+rel)
                b=p.read_bytes()
                name=key=p.name.encode()
                mode=b'100755' if p.stat().st_mode & 0o100 else b'100644'
                files[rel]=sha256(b).hexdigest()
                oid=object_id(b'blob',b)
            entries.append((key,mode+b' '+name+b'\0'+oid))
        need(entries,'empty directory '+str(directory))
        return object_id(b'tree',b''.join(v for k,v in sorted(entries)))
    tree=walk(root).hex()
    return tree,dict(sorted(files.items()))


def parse_manifest(raw):
    need(raw.endswith('\n') and '\r' not in raw,'incomplete manifest')
    items={}
    for line in raw.splitlines():
        m=re.fullmatch(r'([0-9a-f]{64})  (.+)',line)
        need(m,'invalid manifest line')
        h,n=m.groups()
        p=Path(n)
        need(not p.is_absolute() and '..' not in p.parts and n==p.as_posix()
             and n not in items and n!='SHA256SUMS' and '\\' not in n,'invalid manifest path '+n)
        items[n]=h
    need(items,'empty manifest')
    return items


def verify_manifest(root,files,prefix=''):
    name=prefix+'SHA256SUMS'
    raw=(root/name).read_bytes()
    rows=parse_manifest(raw.decode('utf-8'))
    actual={n[len(prefix):]:v for n,v in files.items() if n.startswith(prefix) and n!=name}
    need(set(rows)==set(actual),'manifest membership '+name+' '+str(sorted(set(rows)^set(actual))[:4]))
    for n,h in rows.items():
        need(actual[n]==h,'changed manifest entry '+prefix+n)
    return dict(name=name,entries=len(rows),sha256=sha256(raw).hexdigest())


def aggregate(files,prefix=''):
    rows=[(k[len(prefix):],v) for k,v in sorted(files.items()) if k.startswith(prefix) and k.endswith('.lean')]
    need(rows,'empty Lean set')
    b=''.join(h+'  '+n+'\n' for n,h in rows).encode()
    return dict(count=len(rows),sha256=sha256(b).hexdigest())


def project(root):
    if (root/'lean/verify.sh').is_file():return 'lean'
    if (root/'Short170/checks/verify.py').is_file():return 'Short170'
    raise ValueError('unsupported project layout, expected this edition or the published Short170 tree')


def snapshot(root,built=False):
    label=project(root)
    tree,files=source_files(root,built)
    names=[''] if label=='lean' else ['Short170/','Ruler170/','R1/']
    manifests=[verify_manifest(root,files,n) for n in names]
    commit=None
    if (root/'.git').is_dir():
        commit=git(root,'rev-parse','--verify','HEAD')
        need(COMMIT.fullmatch(commit) and tree==git(root,'rev-parse','HEAD^{tree}'),'checkout differs from HEAD')
        need(not git(root,'status','--porcelain','--untracked-files=no'),'tracked tree changed')
    if commit==OLD:need(tree==OLD_TREE,'historical tree')
    docs={n:h for n,h in files.items() if
          n.endswith(('.tex','.pdf')) and n.startswith('paper/' if label=='lean' else 'Short170/paper/')}
    for title in (['constant','brief'] if label=='lean' else ['direct']):
        for ext in ('.pdf','.tex'):
            need(any(s.endswith('/'+title+ext) for s in docs),'missing '+title+ext)
    sources=aggregate(files,label+'/')
    data=dict(project=label,commit=commit,tree=tree,tree_kind='git' if commit else 'computed',
              files=len(files),manifests=manifests,lean=sources,all_lean=aggregate(files),
              paper=docs,toolchain=(root/label/'lean-toolchain').read_text().strip(),
              lake_manifest=digest(root/label/'lake-manifest.json'),
              source_manifest=digest(root/label/'checks/sources.sha256'))
    need(data['toolchain']=='leanprover/lean4:v4.36.0','toolchain')
    # The same bytes receive different digests with lean/-relative and repository-relative paths.
    if label=='lean':
        need(sources['count']==data['all_lean']['count'] and
             all(n.startswith('lean/') for n in files if n.endswith('.lean')),
             'Lean source outside project')
    return data


def package_revisions(directory):
    pins=json.loads((directory/'lake-manifest.json').read_text())['packages']
    out=[]
    need(len(pins)==len(set(x['name'] for x in pins))==11,'dependency count')
    for item in pins:
        n,rev,url=(item[k] for k in ('name','rev','url'))
        need(COMMIT.fullmatch(rev) and re.fullmatch(r'[-.\w]+',n) and n not in ('.','..'),'package entry')
        p=directory/'.lake/packages'/n
        need(p.is_dir() and not p.is_symlink() and (p/'.git').is_dir(),'package directory '+n)
        head=git(p,'rev-parse','HEAD')
        need(head==rev and git(p,'remote','get-url','origin')==url,'pin '+n)
        need(not git(p,'status','--porcelain','--untracked-files=no'),'edited dependency '+n)
        out.append(dict(name=n,url=url,revision=rev,head=head))
    need([v['head'] for v in out if v['name']=='formal_conjectures']==[UPSTREAM],'reference pin')
    source=directory/'.lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/170.lean'
    need(digest(source)==OFFICIAL,'reference bytes')
    return sorted(out,key=lambda item:item['name'])


def start(root,folder):
    info=snapshot(root)
    dispatched=os.getenv('GITHUB_ACTIONS')=='true'
    target=os.getenv('TARGET_SHA') or os.getenv('GITHUB_SHA') if dispatched else None
    workflow=os.getenv('WORKFLOW_SHA') if dispatched else None
    url=None
    if dispatched:
        need(COMMIT.fullmatch(target or '') and target==info['commit'],'target SHA')
        need(COMMIT.fullmatch(workflow or '') and workflow==git(KIT,'rev-parse','HEAD'),'workflow SHA')
        need(os.environ['RUNNER_OS']=='Linux' and os.environ['RUNNER_ARCH']=='X64','runner')
        url=(os.environ['GITHUB_SERVER_URL']+'/'+os.environ['GITHUB_REPOSITORY']+
             '/actions/runs/'+os.environ['GITHUB_RUN_ID']+'/attempts/'+os.environ['GITHUB_RUN_ATTEMPT'])
    folder.mkdir(parents=True,exist_ok=False)
    save(folder/'start.json',dict(utc_start=stamp(),sources=info,requested=target,workflow_commit=workflow,
         run_url=url,script_sha256=digest(KIT/'ci/review.sh')))
    print('PROJECT',info['project'])
    print('COMMIT',info['commit'] or 'local snapshot')
    print('TREE',info['tree'])
    print('NO COMPILED FILES in the source tree')
    print('GITHUB BUILD CACHE disabled. Restored 0, saved 0.')
    print('LEAN SOURCES OK',info['lean']['count'],info['lean']['sha256'])
    for row in info['manifests']: print('INVENTORY',row['entries'],row['sha256'],row['name'])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['start','check','layout','pins'])
    parser.add_argument('root',type=Path)
    parser.add_argument('folder',nargs='?',type=Path)
    a=parser.parse_args()
    root=a.root.resolve(strict=True)
    if a.mode=='layout':print(project(root));return
    if a.mode=='check':
        print(enc(snapshot(root)),end='')
        return
    if a.mode=='pins':
        print(enc(package_revisions(root/project(root))),end='')
        return
    need(a.folder and root not in a.folder.resolve().parents and a.folder.resolve()!=root,'use an external directory')
    start(root,a.folder)


if __name__=='__main__':
    try:main()
    except (OSError,ValueError,KeyError,subprocess.CalledProcessError) as e:
        sys.exit('SOURCE FAIL '+str(e))
