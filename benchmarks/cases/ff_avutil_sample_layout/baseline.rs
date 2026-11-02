// SPDX-License-Identifier: LGPL-2.1-or-later
#[no_mangle]
pub extern "C" fn layout(channels:u64,mut samples:u64,fmt:u64,mut align:u64,line:&mut u64,size:&mut u64,planes:&mut u64)->bool {
    const WIDTHS:[u64;12]=[1,2,4,4,8,1,2,4,4,8,8,8];
    const LIMIT:u64=i32::MAX as u64;
    let Some(&width)=WIDTHS.get(fmt as usize) else {return false};
    if channels==0 || channels>LIMIT || samples==0 || samples>LIMIT || align>LIMIT {return false;}
    if align==0 {if samples>LIMIT-31 {return false;} samples=(samples+31)&!31;align=1;}
    let overhead=channels*align;
    if overhead>LIMIT || channels*samples>(LIMIT-overhead)/width {return false;}
    let planar=(5..=9).contains(&fmt)||fmt==11;
    *line=((if planar {samples}else{samples*channels})*width+align-1)&!(align-1);
    *planes=if planar {channels}else{1};*size=*line**planes;true
}
