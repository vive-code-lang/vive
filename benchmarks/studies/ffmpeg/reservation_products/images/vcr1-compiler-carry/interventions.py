"""Reissue the R34 selection and altered carry, then compare their native artifacts and full film outputs."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from reservation_products import studies
from reservation_products.images.registered_avi.receiver import whole_decode
from reservation_products.images.vcr1_rows.build import ROOTS
from reservation_products.images.vcr1_rows.intervention import arguments,marker_products,media


def matched_file(actual,reference):
    body = actual.read_bytes()
    if body!=reference.read_bytes():
        raise ValueError(f'{actual} differs from its selected reference {reference}')
    return len(body)


def matched_library(products,source,reference):
    issued = products/'issued'
    selected = issued/(source+'-selective-issuer')
    measured = issued/(source+'-'+reference+'-issuer')
    names = ['vive_'+root+suffix for root in ROOTS for suffix in ('.c','.o')]
    return {name:matched_file(selected/name,measured/name) for name in [*names,'libvive_vcr1.a']}


def main():
    args = arguments(__doc__)
    study = studies()['vcr1-compiler-carry']
    products = study.output(args.cache)
    args.artifacts.mkdir(parents=True,exist_ok=True)
    if args.original:
        original = {k:Path(v) for k,v in (item.split('=',1) for item in args.original)}
        (args.artifacts/'receipt.json').write_text(json.dumps(media(args,original),indent=2)+'\n')
        return
    arms = [origin+'-40c-'+policy for origin in ('release','git') for policy in ('parent','packed','selective')]
    changed = marker_products(study,args,'40c',arms,HERE/'marker.patch')
    libraries = {'1ad':matched_library(products,'1ad','parent'),
                 '40c':matched_library(products,'40c','broad'),
                 'marked':matched_library(changed,'40c','broad')}
    programs = {}
    grades = {}
    golden = args.golden.read_bytes()
    for origin in ('release','git'):
        for source,reference in (('1ad','parent'),('40c','packed')):
            name = origin+'-'+source
            actual = products/(name+'-selective')
            prior = products/(name+'-'+reference)
            programs[name] = {tool:matched_file(actual/tool,prior/tool)
                              for tool in ('ffmpeg','ffprobe','resident','profile-resident')}
            for operation,command in (('file',whole_decode(actual/'ffmpeg',args.film,'yuv410p')),
                                      ('resident',[actual/'resident','1',args.packets])):
                result = subprocess.run(command,capture_output=True,check=True)
                if result.stdout!=golden:
                    raise ValueError(f'{name} {operation} changed the complete 128-frame film')
            grades[name] = {'frames':128,'file_bytes':len(golden),'resident_bytes':len(golden)}
    marked = media(args,{arm:changed/arm for arm in arms})
    receipt = {'selective_source_products':libraries,'complete_program_matches':programs,'nominal_media':grades,
               'unscored_altered_carry':marked}
    (args.artifacts/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')


if __name__=='__main__':
    main()
