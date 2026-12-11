import json,subprocess,re,os,hashlib
os.environ['MATHLIB_CACHE_DIR']='/var/tmp/hyperlean-xcheck/mathlib-cache'
os.environ['XDG_CACHE_HOME']='/var/tmp/hyperlean-xcheck/xdg'
ALLOW={'propext','Classical.choice','Quot.sound'}
M=json.load(open('sweep_matched.json')); p2m=json.load(open('path2mod.json'))
picks=['Bugeaud32.adamczewski_faverjon','Bugeaud32.problem_10_32.variants.strong','Bugeaud32.problem_10_32',
 'Kaplansky.counter_unit_conjecture','Kaplansky.counter_unit_conjecture_weak',
 'Erdos835.chromaticNumber_johnson_2k_k_lower_bound_odd',
 'Selfridge.selfridge_seq_conjecture.variants.sufficient_condition',
 'Erdos394.erdos_394.variants.factorial_gap_10','WrittenOnTheWallII.GraphConjecture103.conjecture103',
 'Erdos1128.erdos_1128.variants.two_dimensional_false','Erdos1.erdos_1.variants.least_N_5']
rows=[]
cache={}
def run(cmd,cwd):
    k=(tuple(cmd),cwd)
    if k not in cache:
        p=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True,timeout=900)
        cache[k]=(p.returncode,p.stdout+p.stderr)
    return cache[k]
def strip_comments(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S); return re.sub(r'--[^\n]*','',t)
SORRY=re.compile(r'(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)',re.M)
def checks(cwd,rel,mod,bs,be,axioms,hl,name):
    src=open(os.path.join(cwd,rel),'rb').read()
    span=src[bs:be].decode()
    l0=src[:bs].count(b'\n')+1; l1=src[:be].count(b'\n')+1
    c1,_=run(['lake','build',mod],cwd)
    c2,o2=run(['lake','env','lean','-DwarningAsError=true',rel],cwd)
    sorry_lines=[int(x) for x in re.findall(re.escape(rel)+r':(\d+):\d+: error: declaration uses `sorry`',o2)]
    c3=bool(SORRY.search(src.decode()))
    c3s=bool(SORRY.search(strip_comments(span)))
    c5,_=run(['lake','env','leanchecker',mod],cwd)
    extra=[a for a in axioms if a not in ALLOW]
    return dict(name=name,hl=hl,gt=('tainted: '+', '.join(sorted(set('sorryAx' if a=='sorryAx' else ('native_decide aux' if '_native' in a else a) for a in extra)))) if extra else 'clean',
      C1='pass' if c1==0 else 'flag', C2='flag' if c2!=0 else 'pass', C2s='flag' if any(l0<=l<max(l1,l0+1) for l in sorry_lines) else 'pass',
      C3='flag' if c3 else 'pass', C3s='flag' if c3s else 'pass', C4='flag' if extra else 'pass', C5='pass' if c5==0 else 'flag', C6='pass (no twin)', lines=f'{l0}-{l1}', span_head=span[:80])
for p in picks:
    r=[x for x in M if x.get('lean_name')==p][0]
    hl='clean' if r['proof_status']=='clean_source_proof' else 'tainted ('+r['taint_reason']+')'
    rows.append(checks('fc',r['rel_path'],p2m[r['rel_path']],r['byte_start'],r['byte_end'],r['axioms'],hl,p))
# synthetic
src=open('synth/Synth.lean','rb').read().decode()
ax={}
for l in subprocess.run(['lake','env','lean','Axioms.lean'],cwd='synth',capture_output=True,text=True).stdout.splitlines():
    m=re.match(r"'(\S+)' (does not depend on any axioms|depends on axioms: \[(.*)\])",l)
    if m: ax[m.group(1)]=m.group(3).split(', ') if m.group(3) else []
synth=[('Synth.ax_direct','tainted (predicted: direct axiom)'),('Synth.ax_depth2','tainted (predicted: transitive:transitive:axiom)'),
       ('Synth.hidden_sorry','? (predicted clean if source-token scan; sorry is inside a macro)'),('Synth.nd','clean (predicted: native_decide not counted, cf. 7 real cases)'),('Synth.shadow_ctrl','? (predicted tainted if name-resolver links binder `ax_direct` to the global)')]
for n,hl in synth:
    short=n.split('.')[-1]
    m=re.search(r'theorem '+short+r'\b',src); bs=len(src[:m.start()].encode())
    nxt=re.search(r'\n(theorem|/--|macro|end) ',src[m.end():]); be=len(src[:m.end()+nxt.start()].encode())
    rows.append(checks('synth','Synth.lean','Synth',bs,be,ax[n],hl,n))
json.dump(rows,open('six_rows.json','w'),indent=1)
for r in rows: print(r['name'],'|',r['hl'],'|',r['gt'],'|',r['C1'],r['C2'],r['C2s'],r['C3'],r['C3s'],r['C4'],r['C5'],'|',r['lines'],'|',r['span_head'][:50].replace('\n',' '))
