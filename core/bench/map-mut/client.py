"""Instantiate the same map setup and output visitor for plain and owning keys and values."""
import importlib.util
from pathlib import Path

here=Path(__file__).resolve().parent
setup_file=here.parent/'map-filter/client.py'
spec=importlib.util.spec_from_file_location('filter_client',setup_file)
setup=importlib.util.module_from_spec(spec)
spec.loader.exec_module(setup)

def fixture(directory,kind):
    path=setup.trace(directory,kind)
    if kind=='word':
        operations=dict(READ_VALUE='set read value',KEY_PAYLOAD='ref.word read key',EDIT_VALUE='set value head',
                        NEW_VALUE='set fresh head',DRAIN_KEY='set id key',DRAIN_VALUE='set payload value')
    else:
        operations=dict(READ_VALUE='owner.load read value 0 else bad_visit',
                        KEY_PAYLOAD='ref.load read key 0 else bad_key',
                        EDIT_VALUE='xor tail head 90\n  owner.store value 0 head else bad_visit\n  owner.store value 1 tail else bad_visit',
                        NEW_VALUE='xor tail head 90\n  owner.from fresh head tail else bad_visit',
                        DRAIN_KEY='owner.load id key 0 else bad_pair',DRAIN_VALUE='owner.load payload value 0 else bad_pair')
    source = """import std.owned_map_core (
  HashMapIterMut, HashMapMutEntry, MapKeyValues, MapOnlyValues, map_iter_mut, map_values_mut,
  map_iter_mut_key, map_iter_mut_next, map_iter_mut_len, map_iter_mut_put, map_iter_mut_close
)
""" + path.read_text()
    key_check='''ref.local entry visit
  call map_iter_mut_key<@T@,@T@> entry key else bad_entry
  @KEY_PAYLOAD@
  drop key
  drop entry
  shl tag id 6
  or tag tag salt
  eq read tag else bad_visit'''
    cleanup=('bad_key:\n  drop key\n' if kind=='owner' else '')+'bad_entry:\n  drop entry\n  jump bad_visit'
    visit=(here/'visit.vive.in').read_text()
    for mode,step,opening,key,labels in [
        ('MapKeyValues','edit_keys','map_iter_mut',key_check,cleanup),
        ('MapOnlyValues','edit_values','map_values_mut','','')]:
        source+='\n'+visit.replace('@MODE@',mode).replace('@STEP@',step).replace('@OPEN@',opening).replace('@CHECK_KEY@',key).replace('@KEY_CLEANUP@',labels)
    source+='\n'+(here/'map.vive.in').read_text()
    for key,val in operations.items():source=source.replace('@'+key+'@',val)
    path.write_text(source.replace('@T@',kind))
    return path
