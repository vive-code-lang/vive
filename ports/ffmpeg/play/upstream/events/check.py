"""Compare FFplay's real SDL event handling after opening multiplexed media."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from play.upstream.observer import observed_player

FIELDS=('paused','step','muted','volume','fullscreen','mode','filter','width','height','video','audio','subtitle')
CASES=(
    ('keys','m,9,0,m,p,Space,s,p,x,q',('-x','73','-y','41')),
    ('display','f,f,w,w,w,resize,expose,left-click,left-click,move,q',('-vf','null','-vf','null')),
    ('streams','a,a,t,t,v,c,q',()),
    ('pointer','resize,right-click,drag,move,q',()),
    ('window-quit','close',()),
    ('reader-quit','reader-quit',()),
    ('key-exit','m',('-exitonkeydown',)),
    ('button-exit','left-click',('-exitonmousedown',)),
)

def instrument(exe,work):
    def rewrite(source):
        marker='static int opt_add_vfilter('
        assert source.count(marker)==1
        return source.replace(marker,(HERE/'observe.h').read_text()+'\n'+marker)
    return observed_player(exe,work,rewrite)

def program_selections(exe,work,env):
    def rewrite(source):
        source=source.replace('#include <SDL.h>','#include <SDL.h>\n'
                              'static int seek_wakes;\n'
                              'static int count_seek_wake(SDL_cond *c) { ++seek_wakes; return SDL_CondSignal(c); }\n'
                              '#define SDL_CondSignal count_seek_wake',1)
        checked='#include <ffplay_events_bridge.h>'
        marker=checked if checked in source else 'static void stream_cycle_channel('
        # In the checked source the macro scope must include both the adapter
        # and the new event loop; the ordinary source scopes its original loop.
        source=source.replace(marker,(HERE/'programs.h').read_text()+'\n'+marker,1)
        marker='static int opt_width('
        fixture=(HERE/'programs_main.h').read_text().replace('#include "seek_cases.h"',(HERE/'seek_cases.h').read_text())
        source=source.replace(marker,fixture+'\n'+marker,1)
        marker='int main(int argc, char **argv)\n{'
        assert source.count(marker)==1
        return source.replace(marker,marker+'\n    return check_programs();',1)
    probe=observed_player(exe,work,rewrite)
    return subprocess.run([probe],env=env,capture_output=True,check=True,timeout=20).stdout

def run(args,work):
    exes=[instrument(getattr(args,key),work/key) for key in ('stock','vive')]
    env=os.environ|{'SDL_VIDEODRIVER':'dummy','SDL_AUDIODRIVER':'dummy','SDL_RENDER_DRIVER':'software'}
    for key in ('DYLD_LIBRARY_PATH','LD_LIBRARY_PATH'):
        env[key]=str(args.sdl_prefix/'lib')+os.pathsep+env.get(key,'')
    observed={}
    for name,script,options in CASES:
        arms=[]
        for index,exe in enumerate(exes):
            trace=work/(name+str(index)+'.tsv')
            trace.unlink(missing_ok=True)
            p=subprocess.run([exe,'-hide_banner','-nostats','-noframedrop',*options,args.media],
                             env=env|{'VIVE_EVENT_SCRIPT':script,'VIVE_EVENT_TRACE':str(trace)},
                             capture_output=True,timeout=20)
            if p.returncode:raise AssertionError((name,exe,p.returncode,p.stderr[-2048:]))
            arms.append([line.split() for line in trace.read_text().splitlines()])
        assert arms[0]==arms[1] and len(arms[0])==len(script.split(',')),(name,arms)
        rows=[dict(event=line[0],**dict(zip(FIELDS,map(int,line[1:])))) for line in arms[1]]
        observed[name]=rows
    keys=observed['keys']
    assert (keys[0]['width'],keys[0]['height'])==(73,41)
    assert keys[1]['muted'] and keys[2]['volume']<keys[1]['volume'] and keys[3]['volume']>keys[2]['volume']
    assert keys[5]['paused'] and not keys[6]['paused'] and keys[7]['step']
    display=observed['display']
    assert display[1]['fullscreen'] and not display[2]['fullscreen'] and display[3]['filter']==1
    assert (display[6]['width'],display[6]['height'])==(47,33)
    assert display[8]['fullscreen']!=display[9]['fullscreen']
    streams=observed['streams']
    assert streams[1]['audio']!=streams[0]['audio'] and streams[2]['audio']==streams[0]['audio']
    assert streams[3]['subtitle']!=streams[4]['subtitle']
    stock=program_selections(args.stock,work/'stock-programs',env)
    checked=program_selections(args.vive,work/'vive-programs',env)
    if stock!=checked:
        pairs=zip(stock.splitlines(),checked.splitlines(),strict=True)
        raise AssertionError(next((pair for pair in pairs if pair[0]!=pair[1]),'different trace length'))
    lines=stock.splitlines()
    volume=sum(row.startswith(b'volume ') for row in lines)
    seeks=sum(row.startswith(b'seek ') for row in lines)
    selections=len(lines)-volume-seeks
    assert selections==108 and volume==4*129*2 and seeks==7344
    assert any(b' -99 -99 ' in row for row in lines)
    denied=[]
    for option,value in [('-x','0'),('-y','invalid'),('-x','2147483648')]:
        failures=[subprocess.run([exe,'-hide_banner',option,value,args.media],env=env,
                                 capture_output=True,timeout=5) for exe in (args.stock,args.vive)]
        assert failures[0].returncode==failures[1].returncode!=0
        assert failures[0].stderr==failures[1].stderr and value.encode() in failures[1].stderr
        denied.append([option,value,failures[1].returncode])
    return {'actions':observed,'program_selections':selections,'volume_changes':volume,'seeks':seeks,'bad_dimensions':denied}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('stock','vive','media','sdl-prefix','out'):
        parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(prefix='ffplay-events-',dir=args.out) as tmp:
        data=run(args,Path(tmp).resolve())
    (args.out/'events.json').write_text(json.dumps(data,indent=2)+'\n')
    print(sum(map(len,data['actions'].values())),'matching SDL event observations,',data['program_selections'],
          'AVProgram selections,',data['volume_changes'],'volume changes,',data['seeks'],'seeks and',
          len(data['bad_dimensions']),'dimension refusals per player')

if __name__=='__main__':main()
