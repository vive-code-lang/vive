# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build the original direct observer and fixed-width row replacements from current registered products."""
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from reservation_products.video import build as linker
ARMS=('previous','before','after')


def locations(cache):
    root=cache/'historical/reservation-products/vc3-weights'
    build=cache/'historical/video-expanded-base/build'
    return root,build


def weight_object(root,arm):
    return root/arm/'providers/dnxhd/dnxhd_scale_weights.o'


def direct(cache,output,cc):
    root,build=locations(cache)
    output.mkdir(parents=True,exist_ok=True)
    result={}
    for arm in ARMS:
        provider=root/arm/'providers/dnxhd'
        dest=output/(arm+'.so')
        subprocess.run([cc,'-O3','-shared','-fPIC','-fvisibility=hidden','-ffunction-sections','-fdata-sections',
                        '-DHAVE_AV_CONFIG_H','-DCONFIG_LIBVIVE_DNXHD=1','-I.', '-Isrc','-I',provider,
                        '-include',provider/'dnxhd_vive.h',HERE/'direct.c','src/libavcodec/dnxhddata.c',
                        weight_object(root,arm),'-Wl,--gc-sections','-Wl,-z,defs','-o',dest],cwd=build,check=True)
        result[arm]=dest
    return result


def fixed(cache,output,cc):
    root,build=locations(cache)
    output.mkdir(parents=True,exist_ok=True)
    checked=root/'after'
    original,=(checked/'providers/dnxhd').glob('*.a')
    command=linker.recipe(build,'ffmpeg_g','libavcodec/libavcodec.a')
    sections={}
    for arm in ARMS:
        section=output/(arm+'.text')
        subprocess.run(['objcopy','-O','binary','--only-section=.text',weight_object(root,arm),section],check=True)
        sections[arm]=section.read_bytes()
    width=(max(map(len,sections.values()))+31)//32*32
    products={}
    for arm in ARMS:
        work=output/arm;work.mkdir(exist_ok=True)
        text=work/'row.text';text.write_bytes(sections[arm]+b'\x90'*(width-len(sections[arm])))
        obj=work/'dnxhd_scale_weights.o'
        subprocess.run(['objcopy','--update-section','.text='+str(text),'--set-section-alignment','.text=16',
                        weight_object(root,arm),obj],check=True)
        archive=work/original.name;shutil.copyfile(original,archive)
        subprocess.run(['ar','rcs',archive,obj],check=True)
        exe=work/'registered'
        linker.link(build,command,[checked/'dnxhddec.o'],[archive],exe,checked/'registered.o')
        products[arm]=exe
    return products,width
