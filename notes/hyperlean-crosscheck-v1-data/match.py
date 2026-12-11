import json,collections
recs=json.load(open('sweep_records.json')); p2m=json.load(open('path2mod.json'))
rows=collections.defaultdict(list)
for l in open('sweep_axioms.tsv'):
    n,m,a=l.rstrip('\n').split('\t'); rows[m].append((n,a.strip('[]').split(', ') if a!='[]' else []))
ALLOW={'propext','Classical.choice','Quot.sound'}
out=[];unm=0
for r in recs:
    m=p2m[r['rel_path']]; s=r['short_name']
    cands=[(n,a) for n,a in rows[m] if n==s or n.endswith('.'+s)]
    if r['full_name'] and '..' not in r['full_name']:
        ex=[c for c in cands if c[0]==r['full_name']]
        if ex: cands=ex
    if len(cands)!=1: unm+=1; r['gt']=None; r['gt_note']=f'{len(cands)} candidates'; out.append(r); continue
    n,a=cands[0]; extra=[x for x in a if x not in ALLOW]
    r['lean_name']=n; r['axioms']=a
    r['gt']='tainted' if extra else 'clean'
    r['gt_kind']=('sorry' if 'sorryAx' in extra else '')+('+native' if any('_native' in x or 'ofReduceBool' in x for x in extra) else '')+('+other' if any(x!='sorryAx' and '_native' not in x and 'ofReduceBool' not in x for x in extra) else '')
    out.append(r)
json.dump(out,open('sweep_matched.json','w'),indent=0)
c=collections.Counter()
for r in out:
    hl='clean' if r['proof_status']=='clean_source_proof' else 'tainted'
    c[(hl,r['taint_reason'].count('transitive') if hl=='tainted' else '-',r['gt'],r.get('gt_kind'))]+=1
for k,v in sorted(c.items(),key=str): print(k,v)
print('unmatched',unm)
for r in out:
    hl='clean' if r['proof_status']=='clean_source_proof' else 'tainted'
    if r['gt'] and r['gt']!=hl: print('DISAGREE',hl,r['gt'],r.get('lean_name'),r['taint_reason'],[x for x in r['axioms'] if x not in ALLOW][:3])
    if r['gt'] is None: print('UNMATCHED',r['full_name'],r['short_name'],r['rel_path'],r['gt_note'])
