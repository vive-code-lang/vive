from pathlib import Path
import importlib.util,json,os,subprocess as sp,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from study import W,ROOT,VIVE,NATIVE,COMPILER,language

D=W/'library';D.mkdir(exist_ok=True)
tests={}
def anchor(name,text):
 p=D/(name+'.vive');p.write_text(text);return p
def check(name,text,reason=None):
 p=anchor(name,text)
 r=sp.run([VIVE,'check',p],capture_output=True,text=True)
 if reason is None:
  assert r.returncode==0,(name,r.stderr)
  tests[name]={'status':'accepted','diagnostic':r.stdout.strip()}
 else:
  assert r.returncode==1 and reason in r.stderr,(name,r.stderr,reason)
  tests[name]={'status':'refused','diagnostic':r.stderr.strip().replace(str(p),p.name)}
 return p

def export(name,src,entry,trusted,denial=None):
 argv=[NATIVE,'export',src,entry,'vive_study_entry']
 for mod in trusted:argv+=['--trust-foreign-module',mod]
 q=sp.run(argv,capture_output=True,text=True)
 if denial:
  assert q.returncode==1 and not q.stdout and denial in q.stderr,(name,q.stderr)
  tests[name]={'status':'refused','diagnostic':q.stderr.strip().replace(str(D)+'/','')}
 else:
  assert q.returncode==0,(name,q.stderr)
  tests[name]={'status':'accepted','native_leaves':sum(line.startswith('extern bool ') for line in q.stdout.splitlines())}
def imp(src):return 'import '+os.path.relpath(src,D)+'\n'
mux=W/'remux/base/mux.vive'
inc=imp(mux)
check('ordinary_generic_moves_resource',inc+'''proc relay<T> in x:T y?:T ok y err x
  move x y
  return ok
end
proc relay_input in x:RemuxInput y?:RemuxInput ok y err x
  call relay<RemuxInput> x y ?
  return ok
end
''')
check('abstract_resource_constructor','''import storage
proc make<R> in h:word out?:R ok out err h
  pack out h
  return ok
end
''',"'out' is not a record")
check('abstract_resource_destructor','''import storage
proc take<R> in r:R h?:word ok h err r
  unpack r h
  return ok
end
''',"'r' is not a record")
check('callee_as_type_parameter','''import storage
proc make<Leaf> in h?:word ok h err -
  call Leaf h ?
  return ok
end
''','unknown procedure')
check('callee_constrained_formal','''import storage
proc make<Leaf:proc> in h?:word ok h err -
  call Leaf h ?
  return ok
end
''','expected a type parameter name')
check('key_protocol_cannot_supply_foreign_leaf',inc+'''proc hash<T:key> in t:T out?:word ok = out err =
  value.hash out t
  return ok
end
proc use in input:RemuxInput out?:word ok = out err =
  call hash<RemuxInput> input out ?
  return ok
end
''','does not satisfy the key bound')
key_control=check('matching_key_operation_is_a_legal_control','''import storage
private record Pair left:word right:word
proc hash<T:key> in t:T out?:word ok = out err =
  value.hash out t
  return ok
end
proc use in a:word b:word out?:word ok = out err =
  locals p:Pair x:word y:word
  set x a
  set y b
  pack p x y
  call hash<Pair> p out else failed
  drop p
  return ok
failed:
  drop p
  return err
end
''')
export('derive_the_fixed_key_operation',key_control,'use',[])
local=check('local_known_resource_and_fixed_leaf','''import storage
resource Handle<Tag> h:word
private foreign trusted nounwind proc raw_acquire c study_acquire in h?:word ok h err -
private foreign trusted nounwind proc raw_close c study_close in h:word ok - err -
private proc acquire_local<Tag> in x?:Handle<Tag> ok x err -
  locals h:word
  call raw_acquire h ?
  pack x h
  return ok
end
private proc close_local<Tag> in x:Handle<Tag> ok - err -
  locals h:word
  unpack x h
  call raw_close h ?
  return ok
end
proc run in answer?:word ok answer err -
  locals x:Handle<word>
  call acquire_local<word> x ?
  call close_local<word> x ?
  set answer 1
  return ok
end
''')
export('module_local_generic_native_export',local,'run',[local])
check('foreign_module_constructor',inc+'''proc forge in h:word input?:RemuxInput ok input err h
  pack input h
  return ok
end
''',"record 'RemuxInput' is private to its module")
check('foreign_module_destructor',inc+'''proc steal in i:RemuxInput h?:word ok h err i
  unpack i h
  return ok
end
''',"record 'RemuxInput' is private to its module")
probe=language.lower(inc+'''proc leak in i:RemuxInput h?:word ok = h err =
  field.word h i h
  return ok
end
''')
check('foreign_module_projected_word',probe,"record 'RemuxInput' is private to its module")
check('cannot_import_private_native_leaf',inc+'''proc direct in h?:word ok h err -
  call raw_input h ?
  return ok
end
''','private to its module')
shared=anchor('shared_handles','''import storage
resource Shared<Tag> h:word
proc adopt<Tag> in bits:word out?:Shared<Tag> ok out err bits
  pack out bits
  return ok
end
''')
# Illustrates why publishing a generic constructor from an arbitrary word is not an equivalent interface.
forge=check('unacceptable_public_bits_constructor_allows_forgery',imp(shared)+'''private record CameraTag id:word
type Camera = Shared<CameraTag>
proc fabricate in bits:word x?:Camera ok x err bits
  call adopt<CameraTag> bits x ?
  return ok
end
''')
foreign_alias=language.lower('''import storage
resource Rogue h:word
private foreign trusted nounwind proc raw_acquire c vm_input_open in h?:word ok h err -
private foreign trusted nounwind proc raw_close c vm_input_close in h:word ok - err -
acquire open_rogue x?:Rogue via raw_acquire
consume close_rogue x:Rogue via raw_close
proc entry in out?:word ok out err -
  locals x:Rogue
  call open_rogue x ?
  call close_rogue x ?
  set out 1
  return ok
end
''')
rogue=check('rogue_local_type_still_requires_its_own_host_grant',foreign_alias)
export('grant_for_mux_cannot_authorize_redeclared_C_symbol',rogue,'entry',[mux],'requires host trust for declaring module')
export('no_grant',rogue,'entry',[],'requires host trust for declaring module')
resource='import storage\nresource File h:word\n'
for name,decl,rules in [
 ('constructor_live_on_error','private foreign trusted nounwind proc raw c study_open in h?:word ok h err h','acquire acquire_file f?:File via raw'),
 ('destructor_retains_owner_on_error','private foreign trusted nounwind proc raw c study_close in h:word ok - err h','consume close_file f:File via raw'),
 ('leaf_preserves_on_both_edges','private foreign trusted nounwind proc raw c study_header in h:word ok = err =','consume close_file f:File via raw'),
 ('cannot_consume_a_multiowner_mapping','private foreign trusted nounwind proc raw c study_close in h:word ok - err -','resource Mapped a:word b:word\nconsume close_file f:Mapped via raw'),
 ('cannot_use_dynamic_word_as_callback','private foreign trusted nounwind proc raw c study_close in h:word selector:word ok - err -','consume close_file f:File via raw')]:
 try: language.lower(resource+decl+'\n'+rules+'\n');raise AssertionError(name)
 except ValueError as e:tests[name]={'status':'template_refused','diagnostic':str(e)}
# A genuinely retaining foreign release is expressible as ordinary checked source, but must not fit consume.
retain=check('retaining_close_needs_explicit_edge','''import storage
resource File h:word
private foreign trusted nounwind proc try_release c study_try_close in h:word ok - err h
proc try_close in file:File ok - err file
  locals h:word
  unpack file h
  call try_release h else retained
  return ok
retained:
  pack file h
  return err
end
''')
# A foreign scalar is no longer represented as an affine resource after unpacking.
# Demonstrate why matching only arity, relying on the expanded ordinary body, would be insufficient.
check('unconstrained_expansion_can_discard_a_retained_raw_handle', '''import storage
resource File h:word
private foreign trusted nounwind proc try_release c study_try_close in h:word ok - err h
proc discard in file:File ok - err -
  locals h:word
  unpack file h
  call try_release h ?
  return ok
end
''')
if COMPILER != 'a1b0682235cc38ab818062cecc247e7ddc0b7e1c':
 declared=anchor('visible_metadata','''import storage
resource Device read serial:word handle:word
''')
 good_reader='''proc read_serial in d:Device out?:word ok = out err =
  locals object:ref<Device> piece:ref<word>
  ref.local object d
  ref.field piece object serial
  ref.word out piece
  drop piece
  drop object
  return ok
end
'''
 check('explicitly_readable_foreign_field',imp(declared)+good_reader)
 check('same_resource_private_handle_stays_private',imp(declared)+good_reader.replace('piece object serial','piece object handle'),"record 'Device' is private to its module")
 check('readability_never_transfers_construction',imp(declared)+'''proc forge in n:word h:word d?:Device ok d err = 
  pack d n h
  return ok
end
''',"record 'Device' is private to its module")
(W/'library-results.json').write_text(json.dumps(tests,indent=2)+'\n')
for k,v in tests.items():print(k,v['status'],v.get('diagnostic','')[:100])
