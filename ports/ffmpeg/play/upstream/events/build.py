"""Build the checked control and event loop for FFplay."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
ROOTS={
    'events':('play_event_run','play_event_recent'),
    'control':('play_event_pause_clock','play_event_step','play_event_display','play_event_dimension'),
    'seek':('play_event_seek',),
}


def library(link,compiler,cc,runtime):
    link.mkdir(exist_ok=True,parents=True)
    header='vive_ffplay_events.h'
    for source,destination in [(header,header),('bridge.h','ffplay_events_bridge.h'),('seek.h','ffplay_events_seek.h')]:
        copyfile(HERE/source,link/destination)
    units={name:HERE/(name+'.vive') for name in (*ROOTS,'cycle')}
    ambient=runtime.parent/'std/ambient_f64.vive'
    narrowing=runtime.parent/'std/native/float_to_int.vive'
    groups=[(units[name],entries,(*units.values(),ambient,narrowing) if name=='events' else (units[name],ambient,narrowing))
            for name,entries in ROOTS.items()]
    archive=archive_exports(link,compiler,runtime,cc,header,'libvive_ffplay_events.a',groups,
                            ('-fno-fast-math','-frounding-math','-ffp-contract=off'),
                            asm_modules={units['events']:(narrowing,),units['seek']:(narrowing,)})
    declarations=set()
    for name,entries in ROOTS.items():
        for entry in entries:
            with (link/(entry+'.c')).open() as unit:
                declarations.update(line for line in unit if line.startswith(('extern bool ffplay_ev_','extern bool ffplay_event_')))
    (link/'ffplay_events_abi.h').write_text(''.join(sorted(declarations)))
    return archive
