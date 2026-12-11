#!/usr/bin/env python3
"""Generate the sweep inputs from HyperLean's released JSONL.
Run from a work dir that contains CanonLeanBridge/ and fc/ (formal-conjectures @ 599cfdfc...).
Writes sweep_records.json, path2mod.json, mods_q.txt, fc/XcheckSweep.lean."""
import json,re
D='CanonLeanBridge/hyperlean_dataset_v1/'
cl=[json.loads(l) for l in open(D+'conjectures_math_solved_formalized.jsonl')]
un=[json.loads(l) for l in open(D+'conjectures_math_solved_unformalized.jsonl')]
tr=[r for r in un if 'transitive' in r['taint_reason']]
fs=sorted(set(r['rel_path'] for r in cl)|set(r['rel_path'] for r in tr))
recs=cl+[r for r in un if r['rel_path'] in fs]
json.dump(recs,open('sweep_records.json','w'))
def q(c): return c if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*",c) else '«'+c+'»'
qm=['.'.join(q(c) for c in f[:-5].replace('.lean','').split('/')) for f in fs]
# some directory names contain dots (e.g. 0805.3777): quote the whole component
qm=[]
for f in fs:
    qm.append('.'.join(q(c) for c in f[:-5].split('/')))
open('mods_q.txt','w').write('\n'.join(qm)+'\n')
json.dump(dict(zip(fs,qm)),open('path2mod.json','w'))
lasts=sorted(set(r['short_name'].split('.')[-1] for r in recs))
body=['import Lean','open Lean Elab Command','',
 'def lasts : List String := ['+', '.join(json.dumps(x) for x in lasts)+']',
 'def mods : List Name := ['+', '.join('`'+m for m in qm)+']',
 'run_cmd do','  let env ← getEnv',
 '  let modIdxs := mods.filterMap (fun m => env.getModuleIdx? m)',
 '  let mut out : Array String := #[]',
 '  for (n, ci) in env.constants.toList do',
 '    match env.getModuleIdxFor? n with',
 '    | some i =>',
 '      if modIdxs.contains i && !n.isInternal then',
 '        match n with',
 '        | .str _ s =>',
 '          if lasts.contains s then',
 '            let axs ← Lean.collectAxioms n',
 '            let mn := env.header.moduleNames[i.toNat]!',
 '            out := out.push s!"{n}\\t{mn}\\t{axs.toList}"',
 '        | _ => pure ()',
 '    | none => pure ()',
 '  IO.FS.writeFile "/var/tmp/hyperlean-xcheck/sweep_axioms.tsv" (String.intercalate "\\n" out.toList)',
 '  logInfo m!"wrote {out.size}"']
open('fc/XcheckSweep.lean','w').write('\n'.join('import '+m for m in qm)+'\n'+'\n'.join(body))
