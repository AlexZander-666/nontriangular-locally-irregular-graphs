import os,sys,re,csv,json,hashlib,subprocess,shutil,time,tomllib,resource
from pathlib import Path as P
from datetime import datetime,timezone
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def utc(): return datetime.now(timezone.utc).isoformat()
def read(*args): return subprocess.check_output(args,text=True).strip()
if not __debug__: raise SystemExit('Use python3 -IB without optimisation')
src=P(__file__).resolve().parent
if src != P.cwd():raise SystemExit('Run from the S directory')
L=src/'lean'
out,pkg=map(P,sys.argv[1:])
root=out/'clean'
def snapshot():
 files={str(f.relative_to(src)):sha(f) for f in src.rglob('*') if f.is_file() and f!=src/'SHA256SUMS'}
 assert not any(f.is_symlink() or f.suffix in ('.olean','.ilean','.ir') for f in src.rglob('*'))
 assert files=={x[66:]:x[:64] for x in (src/'SHA256SUMS').read_text().splitlines()}
 return sha(src/'SHA256SUMS')
assert __debug__ and 'LEAN_PATH' not in os.environ and 'LEAN_SRC_PATH' not in os.environ
assert not root.exists() and not list((out/'cache').iterdir())
start=utc();clock=time.monotonic();sid=snapshot()
print(start,'S',sid,'root absent',root,'empty cache',flush=True)
tools={k:sha(P(shutil.which(k))) for k in ['lean','leanchecker']}
assert tools=={'lean':'79fb1d26fa5a39385d59fdc48a711a14b0710ca6480271acce99b4d177cea085','leanchecker':'ff0394605f58d1a1625c786083eb03c7cf7e7401b7c1b557e6724cc15543826e'}
version=read('lean','--version')
assert 'version 4.33.1,' in version and (L/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
assert sha(L/'lake-manifest.json')=='3cac0ada34e291ff327f621b978d25d7e17393719983ed64de6256ee847de18c'
lock=json.loads((L/'lake-manifest.json').read_text())['packages']
db=list(csv.DictReader((src/'modules.tsv').open(),delimiter='\t'))
order=[r['module'] for r in db]
assert len(order)==len(set(order))==75 and set(order)=={f.stem for f in L.glob('*.lean')}
assert tomllib.loads((L/'lakefile.toml').read_text())['lean_lib'][0]['roots']==order
imports=set()
for r in db:
 m=r['module'];f=L/(m+'.lean')
 assert sha(f)==r['sha256']
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|sorryAx|implemented_by|extern)\b',f.read_text())
 dep=re.findall(r'^import (\S+)',f.read_text(),re.M)
 assert ','.join(dep)==r['imports']
 for k in dep:
  if k in order:assert order.index(k)<order.index(m)
  else:assert k=='Std' or k.startswith('Mathlib.');imports.add(k)
reachable=set()
def walk(m):
 if m in reachable:return
 reachable.add(m)
 for child in re.findall(r'^import (\S+)',(L/(m+'.lean')).read_text(),re.M):
  if child in order:walk(child)
for m in re.findall(r'^import (\S+)',(src/'Inventory.lean').read_text(),re.M):
 if m!='Lean':walk(m)
assert reachable==set(order)
libs=[pkg/d['name']/'.lake/build/lib/lean' for d in lock]
stdlib=P(read('lean','--print-prefix'))/'lib/lean'
def deps():
 info={}
 for d in lock:
  path=pkg/d['name']
  assert read('git','-C',path,'rev-parse','HEAD')==d['rev']
  assert not read('git','-C',path,'status','--porcelain','--untracked-files=no')
  info[d['name']]=d['rev']
 for path in libs+[stdlib]:
  assert not any((path/(m+'.olean')).exists() for m in order)
 for m in sorted(imports):
  obj,=[p/(m.replace('.','/')+'.olean') for p in libs+[stdlib] if (p/(m.replace('.','/')+'.olean')).exists()]
  info[('packages/'+str(obj.relative_to(pkg))) if obj.is_relative_to(pkg) else ('stdlib/'+str(obj.relative_to(stdlib)))]=sha(obj)
 return json.dumps(info,indent=2)+'\n'
before=deps()
assert before==(src/'dependencies.json').read_text()
(out/'dependencies.json').write_text(before)
root.mkdir()
for f in L.iterdir():shutil.copyfile(f,root/f.name)
os.chdir(root)
os.environ['LEAN_PATH']=os.pathsep.join(map(str,[root]+[p for p in libs if p.is_dir()]))
print(version,os.environ['LEAN_PATH'],flush=True)
rows=[]
def run(tag,*cmd):
 t=time.monotonic()
 with (root/(tag+'.log')).open('w') as log:
  ret=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
 elapsed=round(time.monotonic()-t,3)
 print(utc(),' '.join(str(x) for x in cmd),'exit',ret.returncode,elapsed,flush=True)
 ret.check_returncode()
 return elapsed
cc={}
for m in order:
 assert not P(m+'.olean').exists()
 cc[m]=run(m,'lean','-j1','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
assert {p.stem for p in root.glob('*.olean')}==set(order)
for m in order:
 el=run('kernel-'+m,'leanchecker','--verbose',m)
 paths=[P(m+'.lean'),P(m+'.olean'),P(m+'.log'),P('kernel-'+m+'.log')]
 assert paths[-1].read_text().splitlines()==['replaying '+m]
 rows.append([m,*map(sha,paths),cc[m],el])
with (out/'modules.tsv').open('w') as f:
 print('module','source','olean','compile_log','replay_log','compile_sec','replay_sec',sep='\t',file=f)
 for row in rows:print(*row,sep='\t',file=f)
for f in L.iterdir():assert sha(f)==sha(root/f.name)
assert snapshot()==sid and deps()==before
hashes={'AuditProfile41':'01c87e8e2c8914a14b947ee47c068ee5c109ff83d9283da9b15d387aefff29a6','AuditQuota41':'8be130d4b808275ac23a107d6ff7967bc06c14f93d35cff1413bf63bbfad9d91','Audit':'17dcf56068edfcb8d6a1669eeb422bcac820cc8e8c0d85374783d9cf2acef662','Audit41':'b2783bebffecd09886d03a366cee57e27cad1659024bbcd16c11ed12bb9787cf','AuditMass41':'25f66d1399aba794d93529571604d7f05dabf29699a057d7b6f54a5abcd5db04','AuditCost':'7b24f4db8a34b0b837d6f6c5ee34ecca4dc2dbca59fe433d829f61de207fc5b9','ControlsCost':'91e5bb307f2378f441336bf798b0283dde860df5efe9ce71ca46b77f55959716'}
for k,h in hashes.items():assert sha(P(k+'.log'))==h,k
run('examples',sys.executable,'-IB',src/'python/examples.py')
run('compare',sys.executable,'-IB',src/'python/compare.py',root/'ControlsCost.log')
assert sha(P('examples.log'))=='b5c0263d5f5f25e6eb561b69b73cb99a4e1778572b50da92252ec1959c349990'
assert sha(P('compare.log'))=='c5490ac01554404c83be4364190e9cec33f9029096d4947524167bbe9ed10d0c'
info=dict(S=sid,start=start,compile_replay_end=utc(),tools=tools,lean=version,dependencies=sha(out/'dependencies.json'),modules=sha(out/'modules.tsv'),compiled=len(cc),replayed=len(rows),audit=hashes)
(out/'core.json').write_text(json.dumps(info,indent=2)+'\n')
run('inventory','lean','-j1','-DwarningAsError=true',src/'Inventory.lean')
assert snapshot()==sid and deps()==before
assert sha(root/'inventory.jsonl')=='362b289ec5eaad019f35838150c1e36fdb76bd9ac0a743f8b6cb87ef003bf46b'
info.update(end=utc(),inventory=sha(root/'inventory.jsonl'),wall_s=round(time.monotonic()-clock,3))
(out/'run.json').write_text(json.dumps(info,indent=2)+'\n')
