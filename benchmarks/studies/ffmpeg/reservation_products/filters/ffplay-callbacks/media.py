"""Reconstruct the measured S24/S25 bars, stereo PCM and S31 packet stream."""
from pathlib import Path
import struct
import subprocess
import wave


def synthetic_pgs():
    """Two independently drawn opaque bitmap rectangles on a 1920×1080 PGS canvas."""
    rectangles=((180,840,1156,67),(1450,930,123,63))
    composition=struct.pack('>HHBHBBBB',1920,1080,0x10,1,0x80,0,0,len(rectangles))
    windows=bytes([len(rectangles)])
    objects=[]
    for index,(x,y,width,height) in enumerate(rectangles):
        composition+=struct.pack('>HBBHH',index,index,0,x,y)
        windows+=struct.pack('>BHHHH',index,x,y,width,height)
        pixels=bytearray()
        for row in range(height):
            shade=1+(row//8+index)%2
            for length,color in ((width//2,shade),(width-width//2,3-shade)):
                pixels.extend((0,0xc0|(length>>8),length&255,color))
            pixels.extend((0,0))
        header=struct.pack('>HBB',index,0,0xc0)+(4+len(pixels)).to_bytes(3,'big')
        objects.append((0x15,header+struct.pack('>HH',width,height)+pixels))
    palette=bytes([0,0, 0,16,128,128,0, 1,94,195,72,255, 2,171,79,191,255])
    segments=[(0x16,composition),(0x17,windows),(0x14,palette),*objects,(0x80,b'')]
    return [struct.pack('>BH',kind,len(payload))+payload for kind,payload in segments]


def original_pgs(products):
    from reservation_products.counter_build import fate_file
    source=fate_file(products,'sub/pgs_sub.sup').read_bytes()
    offset=0
    segments=[]
    for _ in range(6):
        length=int.from_bytes(source[offset+11:offset+13],'big')
        segments.append(source[offset+10:offset+13+length])
        offset+=13+length
    return segments


def inputs(study, products, work, origin, needed):
    folder=work/('ffplay-media-'+origin)
    folder.mkdir(parents=True,exist_ok=True)
    picture=products.inputs.get('ffplay-picture') or folder/'picture.nut'
    sound=products.inputs.get('ffplay-sound') or folder/'sound.wav'
    pump=products.inputs.get('ffplay-pump') or folder/'pump.mkv'
    movie=folder/'709.mkv'
    ff=[study.exe(products,origin+'-fixtures'),'-nostdin','-v','error','-y']
    need_pump='@pump' in needed and not pump.is_file()
    if (need_pump or '@picture' in needed and not picture.is_file()) and not movie.is_file():
        hues=((62,65,218),(113,184,64),(153,79,191),(203,153,49),(79,197,160),(121,60,194))
        raw=folder/'bars.yuv'
        with raw.open('wb') as output:
            for frame in range(8):
                for plane,(w,h) in enumerate(((96,64),(48,32),(48,32))):
                    output.write(bytes(hues[(x*6//w+frame//2+y*2//h)%6][plane] for y in range(h) for x in range(w)))
        subprocess.run([*ff,'-f','rawvideo','-pixel_format','yuv420p','-video_size','96x64','-framerate','8','-i',raw,
                        '-vf','setparams=range=tv:colorspace=bt709','-c:v','ffv1','-level','3','-color_range','tv',
                        '-colorspace','bt709','-fflags','+bitexact','-flags','+bitexact',movie],check=True)
    if '@picture' in needed and not picture.is_file():
        subprocess.run([*ff,'-i',movie,'-frames:v','1','-pix_fmt','yuv420p','-c:v','rawvideo','-threads','1','-f','nut',picture],check=True)
    if (need_pump or '@sound' in needed) and not sound.is_file():
        pcm=b''.join(struct.pack('<hh',(i*67+31)%15001+1,-((i*73+17)%15001+1)) for i in range(24000))
        with wave.open(str(sound),'wb') as output:
            output.setparams((2,2,24000,24000,'NONE','not compressed'));output.writeframes(pcm)
    if need_pump:
        av=folder/'filter-stereo.mkv'
        subprocess.run([*ff,'-threads','1','-filter_threads','1','-stream_loop','3','-i',movie,'-stream_loop','3','-i',sound,
                        '-t','3.8','-map','0:v','-map','1:a','-vf','format=bgr0','-c:v','ffv1','-pix_fmt','bgr0','-c:a','copy',av],check=True)
        subprocess.run([*ff,'-threads','1','-i',av,'-t','1.9','-map','0:v:0','-map','0:a:0','-c','copy',pump],check=True)
    clips={'@picture':picture,'@sound':sound,'@pump':pump}
    for key,name in (('@subtitle','synthetic-pgs'),('@subtitle-original','pgs-repeated')):
        if key not in needed:continue
        subtitle=folder/(name+'.mkv')
        if key=='@subtitle-original' and 'ffplay-subtitle' in products.inputs:
            subtitle=products.inputs['ffplay-subtitle']
        clips[key]=subtitle
        if subtitle.is_file():continue
        segments=original_pgs(products) if key=='@subtitle-original' else synthetic_pgs()
        repeated=folder/(name+'.sup')
        with repeated.open('wb') as stream:
            for millis in (125,1000,1875):
                for segment in segments:
                    stream.write(b'PG'+(millis*90).to_bytes(4,'big')+bytes(4)+segment)
        video=folder/'subtitle-ramp.yuv'
        with video.open('wb') as stream:
            for t in range(84):
                stream.write(bytes(16+(3*x+7*y+11*t)%220 for y in range(90) for x in range(160)))
                stream.write(bytes([90+t])*3600)
                stream.write(bytes([110+t])*3600)
        subprocess.run([*ff,'-f','rawvideo','-pixel_format','yuv420p','-video_size','160x90','-framerate','12','-i',video,
                        '-itsoffset','0.125','-f','sup','-i',repeated,'-map','0:v','-map','1:s','-pix_fmt','yuv420p',
                        '-vf','setsar=16/15','-color_range','tv','-chroma_sample_location','center',
                        '-c:v','ffv1','-level','3','-threads:v','1','-c:s','copy','-bsf:s','pgs_frame_merge',
                        '-flags','+bitexact','-fflags','+bitexact',subtitle],check=True)
    return clips
