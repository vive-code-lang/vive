"""Compare the executed row code, constants and linker relocations without modifying the input objects."""
import json
import subprocess
import sys
from pathlib import Path

def main(source, out):
    out.mkdir(parents=True, exist_ok=True)
    result = {}
    for name in ['fixed','flat','record','eager','guarded']:
        directory = source / name
        obj = directory / 'row.o'
        sections = {}
        sizes = subprocess.check_output(['size','-A',obj],text=True)
        for line in sizes.splitlines():
            fields = line.split()
            if not fields or not (fields[0]=='.text' or fields[0].startswith('.rodata')):
                continue
            section, length = fields[0], int(fields[1])
            target = out / (name+section)
            subprocess.run(['objcopy','-O','binary','--only-section='+section,obj,target],check=True)
            assert target.stat().st_size==length
            sections[section]=length
        relocations = subprocess.check_output(['readelf','-Wr',obj])
        (out/(name+'.relocations')).write_bytes(relocations)
        result[name] = {'object_bytes':obj.stat().st_size, 'c_bytes':(directory/'row.c').stat().st_size,
                        'sections':sections}
    assert result['flat']['sections']==result['record']['sections']
    for section in result['flat']['sections']:
        assert (out/('flat'+section)).read_bytes()==(out/('record'+section)).read_bytes()
    assert (out/'flat.relocations').read_bytes()==(out/'record.relocations').read_bytes()
    print(json.dumps({'objects':result,'record_and_flat_sections_equal':list(result['flat']['sections']),
                      'record_and_flat_relocations_equal':True},indent=2))

if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
