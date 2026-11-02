from pathlib import Path
import subprocess



def measure(exe: Path, source: Path, out: Path):
    out.mkdir(exist_ok=True)
    rows=[]
    for name,scalar,lane in [('native',0,None),('scalar',1,None),('native-neutral',0,16384),('scalar-edge',1,0)]:
        stock=out/(name+'.stock')
        vive=out/(name+'.checked')
        expressions=['set disable-randomization off','break yuv2monowhite_1_c','run','set $lum = (short*)$rsi',
                     'printf "horizontal-16-23 %d %d %d %d %d %d %d %d\\n", $lum[16], $lum[17], $lum[18], $lum[19], $lum[20], $lum[21], $lum[22], $lum[23]']
        if lane is not None:
            expressions.extend(['set $saved = $lum[18]',f'set $lum[18] = {lane}','disable 1',
                                'finish','set $lum[18] = $saved','continue'])
        else:
            expressions.extend(['disable 1','continue'])
        argv=['gdb','-q','-nx','-batch','-iex','set auto-load off']
        for expr in expressions:argv.extend(['-ex',expr])
        argv.extend(['--args',str(exe),str(source),str(stock),str(vive),'17','0','179',str(scalar),'0'])
        run=subprocess.run(argv,capture_output=True,text=True,check=True)
        (out/(name+'.log')).write_text(run.stdout+run.stderr)
        line=next(l for l in run.stdout.splitlines() if l.startswith('horizontal-16-23 '))
        rows.append(dict(name=name,forced_scalar=bool(scalar),replacement=lane,lanes=list(map(int,line.split()[1:])),
                         stock=stock.read_bytes().hex(),checked=vive.read_bytes().hex(),source=source.read_bytes().hex()))
    for i,j in ((0,2),(1,3)):
        a=bytes.fromhex(rows[i]['stock']);b=bytes.fromhex(rows[j]['stock'])
        rows[j]['changed_wire_bytes']=[(k,x,y) for k,(x,y) in enumerate(zip(a,b)) if x!=y]
    return rows
