from pathlib import Path
import sys,subprocess,concurrent.futures as futures,hashlib,json
root=Path(__file__).resolve().parent
def run(p):
 f=p.relative_to(root)
 o=p.with_suffix('.out')
 a=subprocess.run([sys.executable,'-B','-I',f.name],cwd=p.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 assert a.returncode==0 and a.stdout,(f,a.stdout[-250:])
 o.write_bytes(a.stdout)
 print(f,'ok',len(a.stdout),flush=True)
 return {k:hashlib.sha256(z).hexdigest() for k,z in [('file',p.read_bytes()),('out',a.stdout)]}|{'script':str(f)}
with futures.ThreadPoolExecutor(4) as ex:
 data=list(ex.map(run,sorted([*root.glob('V3/**/check.py'),*root.glob('V3/**/endpoint.py')])))
(root/'run.json').write_text(json.dumps(data,indent=2))
