"""Run from this directory with LEAN_EXEC and MATHLIB_DIR set. No network or builds of dependencies."""
from pathlib import Path
import re,json,os,subprocess,hashlib,concurrent.futures as futures
out=Path(__file__).resolve().parent
os.chdir(out)
lean=os.environ['LEAN_EXEC'];m=Path(os.environ['MATHLIB_DIR'])
assert (m/'.lake/build/lib/lean/Mathlib').is_dir()
packages=m.parent if m.parent.name=='packages' else m/'.lake/packages'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(f) for f in [m/'.lake/build/lib/lean',*sorted(packages.glob('*/.lake/build/lib/lean'))]))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def work(f):
 log=f.with_suffix('.out');txt=f.read_text();n=len(re.findall(r'^\s*#print axioms ',txt,flags=re.M))
 assert n>0 and not re.search(r'\b(sorryAx|admit|sorry|run_cmd|unsafe)\b|^\s*axiom\s',txt,flags=re.M),f
 opts=[lean,'-j2','-s65536','-DwarningAsError=true']
 proc=subprocess.run(opts+[str(f)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 log.write_bytes(proc.stdout);s=proc.stdout.decode()
 assert not proc.returncode and 'sorryAx' not in s,(f,s[:260])
 entries=re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s)
 assert len(entries)==n,(str(f),n,len(entries),s[:100])
 for name,l in entries:assert all(t.strip() in ('','propext','Quot.sound','Classical.choice') for t in l.split(',')),(name,l)
 print(f,n,'ok',flush=True)
 return dict(source=str(f),sha256=sha(f),output=sha(log),queries=n,declarations=[a for a,_ in entries])
ver=subprocess.check_output([lean,'--version'],text=True).strip()
with futures.ThreadPoolExecutor(4) as ex: rows=list(ex.map(work,sorted(Path('.').glob('V3/**/*.lean'))))
Path('checks.json').write_text(json.dumps(dict(compiler=ver,results=rows),indent=2))
print(len(rows),'files',sum(r['queries'] for r in rows),'axiom checks, duplicates possible')
