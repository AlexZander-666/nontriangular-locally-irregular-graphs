"""Check a clean build with read-only prebuilt dependencies."""
import hashlib,json,os,pathlib,re,shutil,subprocess,sys,time
P=pathlib.Path
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def audit(expected,data):
    reports=re.findall(r"^'([^\n]+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",data,re.M)
    if [n for n,_ in reports]!=expected or len(expected)!=len(set(expected)) or not expected:raise ValueError('missing, malformed or duplicate axiom report')
    for name,raw in reports:
        for item in raw.split(',') if raw else []:
            if not re.fullmatch(r'(?:Classical\.choice|Quot\.sound|propext)(?:\.\{u\})?',item.strip()):raise ValueError((name,item))
def controls():
    good="'example' depends on axioms: [propext,\n Classical.choice.{u}, Quot.sound.{u}]"
    audit(['example'],good)
    for bad in (good.replace('Quot.sound.{u}','sorryAx'),good[:-1],good+chr(10)+good,''):
        try:audit(['example'],bad)
        except ValueError:continue
        raise RuntimeError('invalid audit accepted')
def main():
    controls()
    source=P(__file__).resolve().parent
    out=P(sys.argv[1]).resolve()
    pkg=P(sys.argv[2]).resolve()
    out.mkdir(parents=True,exist_ok=False)
    files=sorted([*source.glob('*.lean'),source/'lean-toolchain',source/'lake-manifest.json',source/'lakefile.toml',source/'check.py'])
    hashes={f.name:digest(f) for f in files}
    for f in files:shutil.copyfile(f,out/f.name)
    os.chdir(out)
    os.environ.update(LEAN_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',TMPDIR=str(out),GIT_OPTIONAL_LOCKS='0')
    deps=json.loads(P('lake-manifest.json').read_text())['packages']
    def read(*args):return subprocess.check_output(args,text=True).strip()
    version=read('lean','--version')
    if 'version '+P('lean-toolchain').read_text().strip().split(':v')[1]+',' not in version:raise RuntimeError(version)
    print(version,flush=True)
    def locks():
        for d in deps:
            path=pkg/d['name']
            if read('git','-C',path,'rev-parse','HEAD')!=d['rev'] or read('git','-C',path,'status','--porcelain','--untracked-files=no'):raise ValueError(d['name'])
    locks()
    paths=[out]+[pkg/d['name']/'.lake/build/lib/lean' for d in deps]
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
    order=[]
    def visit(name):
        if name in order:return
        f=P(name+'.lean')
        if not f.exists():
            if not name.startswith('Mathlib.') and name!='Std':raise ValueError(name)
            return
        src=f.read_text()
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool)\b',src):raise ValueError(name+' trust')
        for m in re.findall(r'^import (\S+)',src,re.M):visit(m)
        order.append(name)
    visit('Audit')
    if set(order)!={f.stem for f in source.glob('*.lean')}:raise ValueError('orphan modules')
    (out/'sources.json').write_text(json.dumps(hashes,indent=2))
    def run(tag,*cmd):
        start=time.monotonic()
        with P(tag+'.log').open('w') as log:
            ret=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
        print(time.strftime('%FT%TZ',time.gmtime()),' '.join(cmd),'exit',ret.returncode,round(time.monotonic()-start,3),flush=True)
        ret.check_returncode()
    for m in order:run(m,'lean','-j1','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
    names=re.findall('^#print axioms (.*)$',P('Audit.lean').read_text(),re.M)
    audit(names,P('Audit.log').read_text())
    if digest(P('Audit.log')) != '17dcf56068edfcb8d6a1669eeb422bcac820cc8e8c0d85374783d9cf2acef662':
        raise ValueError('type or axiom transcript differs from the reference build')
    print(len(names),'axiom reports accepted, full type transcript matched',flush=True)
    for m in order:
        run('kernel-'+m,'leanchecker','--verbose',m)
        if 'replaying '+m not in P('kernel-'+m+'.log').read_text().splitlines():raise RuntimeError(m)
    locks()
    if any(digest(f)!=hashes[f.name] or digest(out/f.name)!=hashes[f.name] for f in files):raise ValueError('inputs changed')
    print('PASS',len(order),'modules including Audit',len(names),'declarations')
if __name__=='__main__':main()
