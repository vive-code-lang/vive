"""Original AVBufferPool resource counter, balance checks, and media fixtures."""
import array
import re
import struct


def buffer_fixtures(folder, video_frames, audio_samples):
    folder.mkdir(parents=True, exist_ok=True)
    width, height = 65, 33
    data = bytes((17*x+41*y+7*i+(i%5)*x)&255
                 for i in range(video_frames) for y in range(height) for x in range(width))
    video = folder/'source.gray'
    video.write_bytes(data)
    pixels = bytearray()
    for i in range(video_frames):
        frame = data[i*width*height:(i+1)*width*height]
        pixels.extend(frame)
        for y in range(height):
            pixels.extend(frame[y*width:(y+1)*width][::-1])
    samples = [((i*157+31)%24577)-12288 for i in range(audio_samples)]
    audio = folder/'source.s16le'
    audio.write_bytes(struct.pack('<'+'h'*len(samples), *samples))
    stereo = b''.join(struct.pack('<hh', sample, sample) for sample in samples)
    common = ['-nostdin','-v','error','-threads','1']
    return {
        'video': ([*common,'-f','rawvideo','-pixel_format','gray','-video_size','65x33','-framerate','30','-i',video,
                   '-filter_complex_threads','1','-filter_complex',
                   '[0:v]split[one][two];[two]hflip[flip];[one][flip]vstack=inputs=2[out]',
                   '-map','[out]','-threads','1','-c:v','rawvideo','-pix_fmt','gray','-f','rawvideo'], bytes(pixels)),
        'audio': ([*common,'-f','s16le','-ar','48000','-ch_layout','mono','-i',audio,
                   '-filter_complex_threads','1','-filter_complex','[0:a]asplit[a][b];[a][b]amerge=inputs=2[out]',
                   '-map','[out]','-c:a','pcm_s16le','-f','s16le'], stereo),
    }


def fixtures(out,vframes,samples):
    original=buffer_fixtures(out,vframes,samples)
    mono=array.array('h')
    mono.frombytes((out/'source.s16le').read_bytes())
    mono.reverse()
    args=['-nostdin','-v','error','-threads','1','-filter_threads','1','-f','s16le','-ar','48000',
          '-ch_layout','mono','-i',out/'source.s16le','-af',
          'asetnsamples=n=97:p=0,areverse,asetnsamples=n=61:p=0','-c:a','pcm_s16le','-f','s16le']
    return {'video':original['video'],'audio':(args,mono.tobytes())}


def signatures(source):
    leaves={}
    for sym,params in re.findall(r'private foreign trusted nounwind proc \w+ c (\w+) in (.*?) ok ',source.read_text()):
        leaves[sym]=['?:' in arg for arg in params.split()]
    entries={'vive_pool_init':[False]*5+[True],
             **{'vive_pool_'+s:[False,True] for s in ('get','uninit','return','opaque')}}
    return {**entries,**leaves}


def emit(out,sigs):
    lines=['#include <stdatomic.h>','#include <inttypes.h>','#include <stdio.h>','#include "vive_buffer_pool.h"',
           'typedef struct { _Atomic uint64_t calls, success, nonzero, one; } Counts;',
           f'static Counts counts[{len(sigs)}];']
    for i,(fn,slots) in enumerate(sigs.items()):
        args=','.join('uint64_t '+('*' if ptr else '')+'a'+str(k) for k,ptr in enumerate(slots))
        values=','.join('a'+str(k) for k in range(len(slots)))
        lines.extend([f'bool __real_{fn}({args});',f'bool __wrap_{fn}({args}) '+'{',
                      f'    atomic_fetch_add(&counts[{i}].calls,1);',f'    bool ok=__real_{fn}({values});',
                      f'    if (ok) atomic_fetch_add(&counts[{i}].success,1);'])
        if True in slots:
            last=slots.index(True)
            lines.extend([f'    if (ok && *a{last}) atomic_fetch_add(&counts[{i}].nonzero,1);',
                          f'    if (ok && *a{last}==1) atomic_fetch_add(&counts[{i}].one,1);'])
        lines.extend(['    return ok;','}'])
    lines.append('static void __attribute__((destructor)) done(void) {')
    for i,fn in enumerate(sigs):
        lines.append(f'    fprintf(stderr,"LEAF {fn} %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\\n",'
                     f'atomic_load(&counts[{i}].calls),atomic_load(&counts[{i}].success),'
                     f'atomic_load(&counts[{i}].nonzero),atomic_load(&counts[{i}].one));')
    lines.append('}')
    path=out/'all-leaves.c';path.write_text('\n'.join(lines)+'\n');return path


def balances(counts):
    def n(k,field='calls'):return counts['vive_pool_'+k][field]
    pairs={
        'lock/unlock':(n('lock'),n('unlock')),
        'mutex/init/destruction':(n('init_mutex','success'),n('destroy_mutex')),
        'pool-shell/disposal':(n('shell_new','success')-n('shell_abandon'),n('free_shell')),
        'zero-count/finalizer':(n('count_down','one'),n('finalize')),
        'pool holds/drops':(n('count_up')+n('claim_slot','nonzero'),n('count_down')),
        'published/returned':(n('get','nonzero'),n('return')),
        'returned/pushed':(n('return'),n('cache_push')),
        'bound/finalized entries':(n('bind_entry'),n('free_entry')),
        'new/bound entries':(n('entry_new','success'),n('bind_entry')),
        'data release/entry disposal':(n('free_data'),n('free_entry')),
        'fresh+cached/published':(n('bind_entry')+n('attach_cached','success'),n('count_up')),
        'cache commits/successful attachments':(n('commit_cached'),n('attach_cached','success')),
        'lock sites':(n('get')+n('return')+n('claim_slot','nonzero'),n('lock')),
    }
    for k,(a,b) in pairs.items():
        if a!=b:raise ValueError((k,a,b))
    return {k:a for k,(a,_) in pairs.items()}
