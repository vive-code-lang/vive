"""The key projection and removal capabilities cannot escape through a mutable-entry cursor."""
from pathlib import Path
import json
import os
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
cases={
 'value_key':('MapKeyValues',"""proc bad in entry:ref<HashMapMutEntry<word,word,MapOnlyValues>> key?:ref<word>@entry ok = key err =
  call map_iter_mut_key<word,word> entry key ?
  return ok
end"""),
 'extract':('HashMapFilterVisit',"""proc bad in entry:HashMapMutEntry<word,owner,MapKeyValues> scan?:HashMapFilter<word,owner> key?:word ok scan key err entry
  call map_filter_take<word,owner> entry scan key ?
  return ok
end"""),
 'unpack':('private',"""proc bad in entry:HashMapMutEntry<word,word,MapKeyValues> old?:HashMapFilterVisit<word,word> ok old err entry
  unpack entry old
  return ok
end"""),
 'advance_open':("'iter' is not definitely live","""proc bad in iter:HashMapIterMut<word,word,MapOnlyValues> first?:HashMapMutEntry<word,word,MapOnlyValues> v?:word second?:HashMapMutEntry<word,word,MapOnlyValues> w?:word ok first v second w err iter
  call map_iter_mut_next<word,word,MapOnlyValues> iter first v else empty
  call map_iter_mut_next<word,word,MapOnlyValues> iter second w else restore
  return ok
restore:
  call map_iter_mut_put<word,word,MapOnlyValues> first v iter else restore
empty:
  return err
end"""),
 'abandon':('resource',"""proc bad in entry:HashMapMutEntry<word,owner,MapKeyValues> value:owner ok - err -
  drop value
  drop entry
  return ok
end""")}
result={}
imports = """import std.owned_map_core (
  HashMapFilter, HashMapFilterVisit, HashMapIterMut, HashMapMutEntry, MapKeyValues, MapOnlyValues,
  map_filter_take, map_iter_mut_key, map_iter_mut_next, map_iter_mut_put
)
"""
for name,(reason,body) in cases.items():
    src=out/(name+'.vive');src.write_text(imports+body+'\n')
    bins=issuer/'.lake/build/bin'
    for mode,args in [('check',[bins/'vive','check',src]),('export',[bins/'nativeC','export',src,'bad','vive_bad'])]:
        p=sp.run(args,text=True,capture_output=True)
        assert p.returncode==1 and reason.lower() in p.stderr.lower(),(name,mode,p.stderr)
        result[name+'/'+mode]=p.stderr.strip()
(out/'results.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
