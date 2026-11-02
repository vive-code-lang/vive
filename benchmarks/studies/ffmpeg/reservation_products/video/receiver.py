# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Bound the original video codec clients while preserving their registered timers."""
import array
import gzip
import json
from pathlib import Path
import subprocess
from urllib.request import urlopen
import zlib

from model import Job

HERE=Path(__file__).resolve().parent


def requested(products,name):
    return not products.requested_jobs or name in products.requested_jobs


def program(study,products,arm,name='ffmpeg'):
    return study.exe(products,arm).with_name(name)


def bytes_observer(path):
    data=path.read_bytes()
    if not data:raise ValueError('empty codec output')
    return data


def numbers(path,prefix=None):
    lines=path.read_text().splitlines()
    words=next(s.split()[1:] for s in lines if s.startswith(prefix+' ')) if prefix else lines[-1].split()
    return list(map(int,words))


def resident_timer(path):
    ns,frames,total,witness=numbers(path)
    return {'operation_ns':ns,'frames':frames,'packet_bytes':total,'witness':witness}


def frames_command(exe,film,portable,frames,raw_output=True,pipe=False):
    return [exe,'-nostdin','-v','error',*(['-cpuflags','0'] if portable else []),'-threads','1','-i','pipe:0' if pipe else film,
            '-map','0:v:0','-frames:v',frames,'-threads:v','1','-c:v','rawvideo','-f','rawvideo' if raw_output else 'null','-']


def movie_jobs(study,products,arms,work,with_resident):
    result=[];fixtures=HERE/'prores-family/fixtures'
    for film in ('apco','apch','ap4h'):
        movie=products.inputs.get(film,fixtures/(film+'.mov'));tape=fixtures/(film+'.bin')
        stream=fixtures/(film+'-stream.mov');stream=stream if stream.is_file() else movie
        header=tape.read_bytes()[:8];count=int.from_bytes(header[4:8],'little')
        for mask in (('auto',) if study.id=='prores-frame' else ('auto','portable')):
            portable=mask=='portable';raw={a:frames_command(program(study,products,a),movie,portable,count) for a in arms}
            name=f'{film}-{mask}-resident'
            if with_resident and requested(products,name):
                repetitions=4;cmd={a:[*(['env','PR_FORCE_PORTABLE=1'] if portable else []),program(study,products,a,'resident'),tape,repetitions] for a in arms}
                result.append(Job(name,cmd,bytes_observer,count*repetitions,'frame',resident_timer,qualification=raw))
            for route in ('file','stdin'):
                name=f'{film}-{mask}-{route}'
                if not requested(products,name):continue
                pipe=route=='stdin';source=stream if pipe else movie
                commands={a:frames_command(program(study,products,a),source,portable,count,raw_output=not with_resident,pipe=pipe) for a in arms}
                qualification={a:frames_command(program(study,products,a),source,portable,count,pipe=pipe) for a in arms}
                result.append(Job(name,commands,bytes_observer,count,'frame',qualification=qualification,
                                  discard_timed_stdout=True,stdin_files={a:source for a in arms} if pipe else None))
    return result


def dsp_jobs(study,products,arms,work):
    result=[]
    for label in ('portable-portable10','portable-portable12','portable-bayer12','auto-avx'):
        name='blocks-'+label
        if not requested(products,name):continue
        fixture=study.input(products,label);calls=fixture.stat().st_size//520*16
        cmd={a:[program(study,products,a,'dsp'),label.split('-')[0],fixture,16] for a in arms}
        def observe(path,calls=calls):
            _,n,witness,kind=numbers(path)
            if n!=calls:raise ValueError('wrong ProRes callback count')
            return n,witness,kind
        def timer(path):
            ns,n,witness,kind=numbers(path);return {'operation_ns':ns,'blocks':n,'witness':witness,'kind':kind}
        result.append(Job(name,cmd,observe,calls,'block',timer))
    return result+movie_jobs(study,products,arms,work,False)


def h264_input(study,products,work,film,media):
    if film in products.inputs:return products.inputs[film]
    cache=products.cache/'historical/video-media';cache.mkdir(parents=True,exist_ok=True)
    spec=media[film];dest=cache/Path(spec['file']).name
    if dest.is_file() and dest.stat().st_size==spec['bytes']:return dest
    if film=='b-annexb':
        movie=h264_input(study,products,work,'b-mp4',media)
        subprocess.run([program(study,products,'stock'),'-v','error','-y','-i',movie,'-map','0:v:0','-c:v','copy','-bsf:v','h264_mp4toannexb','-f','h264',dest],check=True)
    else:
        with urlopen('https://fate-suite.ffmpeg.org/'+spec['file'],timeout=90) as response:dest.write_bytes(response.read())
    if dest.stat().st_size!=spec['bytes']:raise ValueError('original H.264 fixture extent differs: '+film)
    return dest


def h264_jobs(study,products,arms,work):
    result=[];media=json.loads((study.directory/'media.json').read_text());frames=3
    for name in ('mba-cabac','b-mp4','high422','high422-10','panasonic-10'):
        label='edges-'+name
        if not requested(products,label):continue
        tape=study.input(products,label);units=tape.stat().st_size//8*8
        commands={a:[program(study,products,a,'direct'),tape,8] for a in arms};qualification={a:[program(study,products,a,'direct')] for a in arms}
        def oracle(path):
            data=path.read_bytes()
            if len(data)!=1628672:raise ValueError('incomplete H264DSP decision responses')
            return data
        def timer(path,units=units):
            witness,count,ns=numbers(path)
            if count!=units:raise ValueError('wrong edge count')
            return {'operation_ns':ns,'edge_decisions':count,'witness':witness}
        result.append(Job(label,commands,oracle,units,'edge',timer,qualification=qualification))
    for name in ('mba-cabac','b-mp4','b-annexb','baseline','high422','high422-10','panasonic-10','toshiba-cabac'):
        for route in ('resident','file','stdin'):
            if route=='stdin' and name=='b-mp4':continue
            label=name+'-'+route
            if not requested(products,label):continue
            film=h264_input(study,products,work,name,media);raw=film.suffix!='.mp4';commands={};qual={};outputs={}
            for a in arms:
                if route=='resident':
                    exe=program(study,products,a,'registered');common=[exe,film,32768,1,'auto',frames];fmt='raw' if raw else 'auto';outputs[a]=work/(label+'-'+a+'.pixels');commands[a]=[*common,'-',fmt];qual[a]=[*common,outputs[a],fmt]
                else:
                    commands[a]=[program(study,products,a),'-nostdin','-v','error','-threads','1',*(['-f','h264'] if raw else []),'-i','pipe:0' if route=='stdin' else film,'-map','0:v:0','-frames:v',frames,'-threads','1','-c:v','rawvideo','-f','framecrc','-']
            if route=='resident':
                def timer(path):
                    ret,packets,n,pixels,ns=numbers(path,'H264_DECODE')
                    if n!=frames or pixels<1:raise ValueError('incomplete H.264 decode')
                    return {'operation_ns':ns,'frames':n,'pixels_bytes':pixels,'packets':packets,'decoder_status':ret}
                result.append(Job(label,commands,bytes_observer,frames,'frame',timer,qualification=qual,output_files=outputs))
            else:
                def crc(path):
                    lines=tuple(s for s in path.read_bytes().splitlines() if s and not s.startswith(b'#'))
                    if len(lines)!=frames:raise ValueError('wrong FFmpeg frame count')
                    return lines
                result.append(Job(label,commands,crc,frames,'frame',stdin_files={a:film for a in arms} if route=='stdin' else None))
    return result


def encoder_frame(width,height,fmt,pattern,ks):
    data=array.array('H');state=10037 if ks else 31337
    for plane in range(4 if fmt.startswith('yuva') else 3):
        size=(width+1)//2 if fmt.startswith('yuv422') and plane in (1,2) else width
        for y in range(height):
            for x in range(size):
                state=(state*1664525+1013904223)&0xffffffff
                if pattern=='flat':value=64 if plane==3 else 512
                elif pattern=='noise':value=state>>22
                elif ks:value=(5*x+11*y+43*plane+((x//3)^(y//3))*17)&1023
                else:value=(7*x+13*y+71*plane+((x//5)^(y//3))*46)&1023
                data.append(value)
    return data.tobytes()


def packet_observer(path):
    data=path.read_bytes();pos=0;packets=[]
    while pos<len(data):
        size=int.from_bytes(data[pos:pos+4],'big');packet=data[pos:pos+size]
        if size<8 or len(packet)!=size or packet[4:8]!=b'icpf':raise ValueError('invalid complete ProRes packet')
        packets.append(packet);pos+=size
    if len(packets)!=4:raise ValueError('incomplete registered packet history')
    return tuple(packets)


def encoder_jobs(study,products,arms,work):
    ks=study.id=='prores-ks';shapes=json.loads((study.directory/'encoder-shapes.json').read_text());result=[]
    for row in shapes:
        if ks:shape,fmt,pattern,field,layout,*options=row
        else:fmt,shape,pattern,field,layout=row;options=[]
        width,height=map(int,shape.split('x'));label='encode-'+shape+'-'+fmt+'-'+pattern
        if not requested(products,label):continue
        generators=json.loads((study.directory/'frame-generators.json').read_text());generator=generators[shape+'-'+fmt+'-'+pattern]['generator'];raw=work/(label+'.raw');raw.write_bytes(encoder_frame(width,height,fmt,pattern,generator=='ks'));roles=[a for a in arms if a!='stock' or (field=='p' and int(layout)==0)]
        commands={};qualification={};outputs={}
        for a in roles:
            suffix=([str(options[0]),str(options[1]),str(options[2]),'-1',str(options[3]),'1'] if ks else [])
            argv=['prores_ks' if ks else 'prores_aw',fmt,width,height,-99,field,layout,raw];end=[4,'public','Vive',*suffix] if ks else [4,'public','Vive'];outputs[a]=work/(label+'-'+a+'.packets')
            commands[a]=[program(study,products,a,'registered'),*argv,'-',*end];qualification[a]=[program(study,products,a,'packets'),*argv,outputs[a],*end]
        def timer(path):
            ns,total,witness,n=numbers(path,'clock')
            if n!=4 or total<1:raise ValueError('incomplete registered encode')
            return {'operation_ns':ns,'frames':n,'packet_bytes':total,'witness':witness}
        result.append(Job(label,commands,packet_observer,4,'frame',timer,qualification=qualification,output_files=outputs))
    # The original complete command decodes a source movie, scales a frame, encodes and muxes a fragmented MOV.
    source=products.inputs.get('encoder-movie')
    for route,size in [('file','320:180'),('stdin','320:180'),('file','1920:1080')]:
        label='transcode-'+route+'-'+size.replace(':','x')
        if not requested(products,label):continue
        if source is None:
            cache=products.cache/'historical/video-media';cache.mkdir(parents=True,exist_ok=True);source=cache/'Sequence_1-Apple_ProRes_422_Proxy.mov'
            if not source.is_file():
                with urlopen('https://fate-suite.ffmpeg.org/prores/'+source.name,timeout=90) as response:source.write_bytes(response.read())
        pipe=route=='stdin'
        input_path=source
        if pipe:
            input_path=products.inputs.get('encoder-stream')
            if input_path is None:
                input_path=work/'encoder-stream.mov'
                with input_path.open('wb') as stream:
                    subprocess.run([program(study,products,'stock'),'-v','error','-nostdin','-i',source,
                                    '-map','0:v:0','-c:v','copy','-movflags','frag_keyframe+empty_moov+default_base_moof',
                                    '-f','mov','pipe:1'],stdout=stream,check=True)
        cmd={a:[program(study,products,a),'-nostdin','-v','error','-threads','1','-i','pipe:0' if pipe else input_path,'-map','0:v:0','-an','-frames:v','1','-vf','scale='+size,'-pix_fmt','yuv422p10le','-threads:v','1','-c:v','prores_ks' if ks else 'prores_aw','-movflags','frag_keyframe+empty_moov+default_base_moof','-f','mov','pipe:1'] for a in arms}
        def movie(path):
            data=bytes_observer(path)
            if b'moof' not in data or b'icpf' not in data:raise ValueError('missing MOV fragment or ProRes packet')
            return data
        result.append(Job(label,cmd,movie,1,'frame',stdin_files={a:input_path for a in arms} if pipe else None))
    return result



def alpha_jobs(study,products,arms,work):
    rows=[]
    for clip in json.loads((study.directory/'clips.json').read_text()):
        name=clip['name'];labels=[name+'-resident',name+'-command']
        if not any(requested(products,k) for k in labels):continue
        if name in products.inputs:film=products.inputs[name]
        elif 'file' in clip:film=study.directory/clip['file']
        else:
            cache=products.cache/'historical/video-media';cache.mkdir(parents=True,exist_ok=True);film=cache/Path(clip['fate']).name
            if not film.is_file():
                with urlopen('https://fate-suite.ffmpeg.org/'+clip['fate'],timeout=90) as response:film.write_bytes(response.read())
        if film.stat().st_size!=clip['bytes']:raise ValueError('original ProRes alpha film extent differs')
        raw={a:[program(study,products,a),'-v','error','-threads','1','-i',film,'-map','0:v','-threads:v','1','-c:v','rawvideo','-f','rawvideo','pipe:1'] for a in arms}
        if requested(products,labels[0]):
            cmd={a:[program(study,products,a,'resident'),2,film] for a in arms}
            def timer(path):
                ns,frames,pixels,witness=numbers(path)
                if min(frames,pixels)<1:raise ValueError('incomplete ProRes alpha decode')
                return {'operation_ns':ns,'frames':frames,'active_pixels':pixels,'witness':witness}
            rows.append(Job(labels[0],cmd,bytes_observer,2,'movie pass',timer,qualification=raw))
        if requested(products,labels[1]):
            commands={a:[*args[:-2],'framecrc','pipe:1'] for a,args in raw.items()}
            rows.append(Job(labels[1],commands,bytes_observer,1,'movie',qualification=raw))
    return rows


def vc3_jobs(study,products,arms,work):
    rows=[]
    for case in json.loads((study.directory/'clips.json').read_text()):
        label=case['name']
        if not requested(products,label):continue
        source=work/(label+'.raw');source.write_bytes(gzip.decompress((study.directory/'fixtures'/(label+'.raw.gz')).read_bytes()))
        if source.stat().st_size!=case['frame_bytes']:raise ValueError('wrong sampled VC-3 plane extent')
        cmd={a:[program(study,products,a),'-nostdin','-hide_banner','-v','error','-y','-filter_threads','1','-f','rawvideo','-pixel_format',case['pixel'],'-video_size',str(case['width'])+'x'+str(case['height']),'-framerate','25','-i',source,'-map','0:v:0','-threads:v','1','-c:v','dnxhd','-flags:v','+bitexact',*case['options'],'-frames:v','1','-f','dnxhd','pipe:1'] for a in arms}
        def observed(path,case=case):
            data=bytes_observer(path)
            if 'expected_crc32' in case and (len(data)!=case['expected_packet_bytes'] or f'{zlib.crc32(data):08x}'!=case['expected_crc32']):raise ValueError('VC-3 packet differs from original encoder')
            return data
        rows.append(Job(label,cmd,observed,1,'frame'))
    return rows

def staged_jobs(study,products,arms,work):
    result=[];fixtures=study.directory/'fixtures'
    for label,names,loops in [('real-profile-packets',('apco','apch','ap4h'),64),('mixed-packet-history',('mixed',),16)]:
        if not requested(products,label):continue
        body=b''.join((fixtures/(name+'.bin')).read_bytes() for name in names);tape=work/(label+'.bin');tape.write_bytes(body);pos=0;records=0
        while pos<len(body):
            if len(body)-pos<32:raise ValueError('truncated original AVParser event header')
            size=int.from_bytes(body[pos:pos+4],'little');pos+=32+size;records+=1
        if pos!=len(body) or not records:raise ValueError('invalid original AVParser event tape')
        commands={};qual={};outputs={}
        for arm in arms:
            exe=program(study,products,arm,'registered');outputs[arm]=work/(label+'-'+arm+'.records');qual[arm]=[exe,'record',tape,outputs[arm],'-'];commands[arm]=[exe,'clock',tape,loops,'-']
        def timer(path,expected=records*loops):
            calls,state,ns=numbers(path)
            if calls!=expected:raise ValueError('incorrect AVParser call count')
            return {'operation_ns':ns,'packets':calls,'state':state}
        result.append(Job(label,commands,bytes_observer,records*loops,'packet',timer,qualification=qual,output_files=outputs))
    return result


def v210_inputs(study,products,work,shapes):
    movie=products.inputs.get('movie')
    if movie is None:
        cache=products.cache/'historical/video-media';cache.mkdir(parents=True,exist_ok=True);movie=cache/'v210_720p-partial.avi'
        if not movie.is_file():
            with urlopen('https://fate-suite.ffmpeg.org/v210/'+movie.name,timeout=90) as response:movie.write_bytes(response.read())
    if movie.stat().st_size!=3145728:raise ValueError('the original partial FATE AVI is 3 MiB')
    exe=program(study,products,'stock');base=[exe,'-nostdin','-v','error','-threads','1','-i',movie,'-frames:v','1','-threads','1'];files={}
    for w,h in shapes:
        scale=['-vf',f'scale={w}:{h}'];planes={}
        for depth,pixfmt in [(8,'yuv422p'),(10,'yuv422p10le')]:
            kind='enc'+str(depth);data=subprocess.check_output([*base,*scale,'-pix_fmt',pixfmt,'-c:v','rawvideo','-f','rawvideo','pipe:1']);f=work/f'{w}x{h}-planes{depth}';f.write_bytes(data);planes[depth]=data;files[(w,h,kind)]=f
            if len(data)!=w*h*2*(1 if depth==8 else 2):raise ValueError('wrong FATE plane extent')
        argv=[*base,'-c:v','copy'] if w==1280 else [*base,*scale,'-pix_fmt','yuv422p10le','-c:v','v210'];f=work/f'{w}x{h}-v210';f.write_bytes(subprocess.check_output([*argv,'-f','rawvideo','pipe:1']));files[(w,h,'v210')]=f
        words=array.array('H');words.frombytes(planes[10]);luma=w*h;chroma=luma//2;out=bytearray();pending=[]
        for i in range(chroma):
            pending.extend([words[luma+i],words[2*i],words[luma+chroma+i],words[2*i+1]])
            while len(pending)>=3:
                a,b,c=pending[:3];del pending[:3];out.extend((a<<22|b<<12|c<<2).to_bytes(4,'big'))
        if pending:
            a,b,c=(pending+[0,0])[:3];out.extend((a<<22|b<<12|c<<2).to_bytes(4,'big'))
        f=work/f'{w}x{h}-v210x';f.write_bytes(out.ljust(((w+47)//48)*128*h,b'\0'));files[(w,h,'v210x')]=f
    return files


def v210_jobs(study,products,arms,work):
    selected=[]
    for mask in ('auto','scalar'):
        for w,h in ((1280,720),(350,288),(26,7)):
            for kind in ('enc8','enc10','v210','v210x'):
                for route in (('resident','file','stdin') if w==1280 else ('resident',)):
                    name=f'{kind}-{w}x{h}-{mask}-{route}'
                    if requested(products,name):selected.append((name,mask,w,h,kind,route))
    files=v210_inputs(study,products,work,sorted({(v[2],v[3]) for v in selected}));result=[]
    for name,mask,w,h,kind,route in selected:
        wire=files[w,h,kind];encoded=kind.startswith('enc');pipe=route=='stdin';n=2 if w==1280 else 8 if w==350 else 48
        pre=['-nostdin','-v','error',*(['-cpuflags','0'] if mask=='scalar' else []),'-threads','1','-f','rawvideo' if encoded else kind,*(['-pixel_format','yuv422p' if kind=='enc8' else 'yuv422p10le'] if encoded else []),'-video_size',f'{w}x{h}','-i','pipe:0' if pipe else wire,'-threads','1','-c:v','v210' if encoded else 'rawvideo','-f']
        qual={a:[program(study,products,a),*pre,'rawvideo','pipe:1'] for a in arms}
        if route=='resident':
            cmd={a:['env','V210_INPUT='+str(wire),program(study,products,a,'registry'),mask,kind,w,h,n] for a in arms}
            def timer(path,n=n):
                fields=path.read_text().split();count,returned=int(fields[3]),int(fields[4]);ns,cpu=map(int,fields[-2:])
                if count!=n or returned!=n:raise ValueError('incomplete registered v210 codec call')
                return {'operation_ns':ns,'operation_cpu_ns':cpu,'frames':n,'witness':int(fields[5])}
            result.append(Job(name,cmd,bytes_observer,n,'frame',timer,qualification=qual))
        else:
            cmd={a:[program(study,products,a),*pre,'framecrc','pipe:1'] for a in arms};result.append(Job(name,cmd,bytes_observer,1,'frame',qualification=qual,stdin_files={a:wire for a in arms} if pipe else None))
    return result

def jobs(study,products,work):
    arms=list(study.manifest['arms'])
    if study.id=='h264-deblock':return h264_jobs(study,products,arms,work)
    if study.id=='prores-dsp':return dsp_jobs(study,products,arms,work)
    if study.id in ('prores-family','prores-frame'):return movie_jobs(study,products,arms,work,True)
    if study.id=='prores-alpha':return alpha_jobs(study,products,arms,work)
    if study.id=='vc3-encoder':return vc3_jobs(study,products,arms,work)
    if study.id=='v210':return v210_jobs(study,products,arms,work)
    if study.id=='prores-staged-parser':return staged_jobs(study,products,arms,work)
    return encoder_jobs(study,products,arms,work)
