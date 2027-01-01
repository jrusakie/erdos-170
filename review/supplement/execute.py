"""One child at a time, in a clean environment with local logs and memory accounting."""
import hashlib
import json
import os
from pathlib import Path
import platform
import signal
import subprocess as sp
import time

def need(ok,message):
    if not ok:
        raise ValueError(message)

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def write_json(path,value):
    with Path(path).open('x',encoding='utf-8') as out:
        json.dump(value,out,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False)
        out.write('\n')

def pressure():
    if platform.system()=='Darwin':
        return int(sp.check_output(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level']))
    return 1

class Runner:
    def __init__(self,project,vendor,toolchain,work,limit_mib=11264):
        self.home=work/'temporary'
        self.home.mkdir()
        self.work=work
        self.limit=limit_mib
        paths=[project/'.lake/build/lib/lean',toolchain/'lib/lean',vendor]
        need(all(p.is_dir() and os.pathsep not in str(p) for p in paths),'Lean path')
        self.env=dict(HOME=str(self.home),TMPDIR=str(self.home),PATH=f'{toolchain}/bin:/usr/bin:/bin:/usr/sbin:/sbin',
                      LANG='C.UTF-8',LEAN_SYSROOT=str(toolchain),LEAN_PATH=os.pathsep.join(map(str,paths)),
                      LEAN_ABORT_ON_PANIC='1',LEAN_NUM_THREADS='1',RUST_BACKTRACE='0',
                      MallocSpaceEfficient='1',PYTHONDONTWRITEBYTECODE='1')
        self.records={}

    def run(self,tag,cmd,*,feed=None,code=0):
        """Check status exactly. Keep the output even on an unexpected failure."""
        need(tag not in self.records and pressure()==1,'memory pressure or repeated command')
        out=self.work/(tag+'.txt')
        err=self.work/(tag+'.err')
        start=time.monotonic()
        peak=0
        print('Running',tag,flush=True)
        with out.open('xb') as o,err.open('xb') as e:
            p=sp.Popen(cmd,cwd=self.work,env=self.env,stdin=feed if feed is not None else sp.DEVNULL,
                       stdout=o,stderr=e,start_new_session=True)
            try:
                while p.poll() is None:
                    r=sp.run(['/bin/ps','-p',str(p.pid),'-o','rss='],stdout=sp.PIPE,stderr=sp.DEVNULL)
                    if r.returncode==0 and r.stdout.strip().isdigit():
                        peak=max(peak,int(r.stdout))
                        need(peak<=self.limit*1024,'memory budget for '+tag)
                    need(pressure()<4,'critical memory pressure during '+tag)
                    try:p.wait(timeout=.6)
                    except sp.TimeoutExpired:pass
                p.wait()
            finally:
                if p.poll() is None:
                    os.killpg(p.pid,signal.SIGTERM)
                    try:p.wait(timeout=10)
                    except sp.TimeoutExpired:
                        os.killpg(p.pid,signal.SIGKILL)
                        p.wait()
                self.records[tag]=dict(exit_code=p.returncode,elapsed_s=round(time.monotonic()-start,3),
                                       sampled_peak_KiB=peak,stdout_sha256=sha(out),stderr_sha256=sha(err))
                write_json(self.work/(tag+'.json'),self.records[tag])
        print(tag,p.returncode,self.records[tag]['elapsed_s'],'s',peak,'KiB',flush=True)
        need(p.returncode==code,f'unexpected exit for {tag}, inspect {tag}.err and {tag}.txt')
        return out,err
