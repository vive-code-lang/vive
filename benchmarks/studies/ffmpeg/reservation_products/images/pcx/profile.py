#!/usr/bin/env python3
"""Count instructions inside FFmpeg's registered PCX encoder and compare the frozen row packer."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def counters(path):
    output=subprocess.check_output(['callgrind_annotate','--auto=no','--inclusive=no','--threshold=100',
                                    '--show=Ir',path],text=True)
    lines=[]
    for line in output.splitlines():
        match=re.match(r'\s*([\d,]+)\s+\([^)]*%\)\s+(.+)',line)
        if match:
            lines.append({'instructions':int(match[1].replace(',','')),'function':match[2].strip()})
    total=next(row['instructions'] for row in lines if row['function']=='PROGRAM TOTALS')
    return {'total_instructions':total,'functions':[row for row in lines if row['function']!='PROGRAM TOTALS'][:18]}


def section(path,work):
    dest=work/(path.parent.parent.name+'-'+path.stem+'.text')
    subprocess.run(['objcopy','-O','binary','--only-section=.text',path,dest],check=True)
    return dest.read_bytes()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,required=True)
    parser.add_argument('--origin',choices=('git','official'),default='git')
    parser.add_argument('--artifacts',type=Path)
    parser.add_argument('--images',type=int,default=8)
    args=parser.parse_args()
    root=args.cache/'historical/reservation-products/pcx'/args.origin
    with tempfile.TemporaryDirectory(prefix='vive-pcx-profile-') as temp:
        work=args.artifacts or Path(temp);work.mkdir(parents=True,exist_ok=True)
        compared={}
        for name in ('pcx_pack_line','pcx_write_header','pcx_write_palette','pcx_encode_layout'):
            old=root/'tuned/provider'/name;new=root/'driver/provider'/name
            before=section(old.with_suffix('.o'),work);after=section(new.with_suffix('.o'),work)
            compared[name]={'emitted_c_equal':old.with_suffix('.c').read_bytes()==new.with_suffix('.c').read_bytes(),
                            'machine_text_equal':before==after,'previous_text_bytes':len(before),'selected_text_bytes':len(after)}
        rows={}
        for fmt,width in [('rgb24',640),('pal8',641)]:
            reference=None;rows[fmt]={}
            for arm in ('stock','fixed-c','tuned','driver','matched-prior'):
                prefix=work/(fmt+'-'+arm);packet=prefix.with_suffix('.pcx');profile=prefix.with_suffix('.cg')
                with prefix.with_suffix('.log').open('w') as log:
                    subprocess.run(['valgrind','--tool=callgrind','--collect-atstart=no',
                                    '--toggle-collect=pcx_encode_frame','--callgrind-out-file='+str(profile),
                                    root/arm/'observer','encode',fmt,str(width),'96','8','0',str(args.images),packet],
                                   stdout=log,stderr=subprocess.STDOUT,check=True)
                data=packet.read_bytes()
                if reference is None:reference=data
                if data!=reference:raise ValueError(f'{fmt} {arm} produced a different complete packet')
                rows[fmt][arm]={'packet_bytes':len(data),**counters(profile)}
        report={'origin':args.origin,'height':96,'images':args.images,'scoped_function':'pcx_encode_frame',
                'compiled_helpers':compared,'profiles':rows}
        result=json.dumps(report,indent=2)+'\n'
        if args.artifacts:(work/'report.json').write_text(result)
        print(result,end='')


if __name__=='__main__':
    main()
