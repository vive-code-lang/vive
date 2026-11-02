// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,write,result};
const TAPS:[[usize;16];6]=[
    [5,6,7,8,6,7,8,9,7,8,9,10,8,9,10,11],
    [3,4,5,6,2,3,4,5,1,2,3,4,0,1,2,3],
    [20,21,22,23,3,4,5,6,2,20,21,22,1,3,4,5],
    [20,3,2,1,21,4,20,3,22,5,21,4,23,6,22,5],
    [21,22,23,24,5,6,7,8,22,23,24,25,6,7,8,9],
    [21,5,22,6,22,6,23,7,23,7,24,8,24,8,25,9]
];
#[no_mangle]
pub unsafe extern "C" fn rust_video_intra_spatial(p:*mut u8,n:usize,origin:u64,stride:u64,depth:u64,h:u64,
                                                   mode:u64,right:u64,kind:u64,out:*mut u64)->bool{
    if !admitted([write(p,n),result(out)]) {return false;}
    if kind==0 {if h!=4||depth!=8||right>u32::MAX as u64||!(7..=12).contains(&mode){return false;}}
    else if kind!=1||mode!=3||!matches!(h,8|16)||!matches!(depth,8|10){return false;}
    let columns=if kind==0 {4}else{8};
    let unit=if depth==8{1}else{2};
    let (width,n,reverse,pitch)=(columns*unit,n as u64,(stride as i64)<0,(stride as i64).unsigned_abs());
    let (top,left,corner)=(kind==1||mode!=12,kind==1||matches!(mode,8|9|10|12),kind==1||matches!(mode,8|9|10));
    if pitch<width||pitch%unit!=0||n<width||origin>n-width||pitch>(if reverse{origin}else{n-width-origin})/(h-1){return false;}
    if top&&pitch>(if reverse{n-width-origin}else{origin}){return false;}
    if left&&(origin<unit||(reverse&&pitch>(origin-unit)/(h-1))){return false;}
    if corner&&origin.wrapping_sub(stride)<unit{return false;}
    let at=|x:i64,y:i64|(origin as i64+y*stride as i64+x*unit as i64)as usize;
    let get=|x,y|{let i=at(x,y);i32::from(*p.add(i))+if unit==2 {256*i32::from(*p.add(i+1))}else{0}};
    if kind==0{
        let mut edge=[0i32;13];
        let transpose=matches!(mode,10|12);
        for k in 0..4 {
            if top{edge[if transpose{3-k}else{5+k}]=get(k as i64,-1);}
            if left{edge[if transpose{5+k}else{3-k}]=get(-1,k as i64);}
            edge[9+k]=((right>>(8*k))&255)as i32;
        }
        if mode==12 {let v=edge[8];edge[9..].fill(v);}
        if corner{edge[4]=get(-1,-1);}
        for (i,&code) in TAPS[(mode-7)as usize].iter().enumerate(){
            let a=code&15;
            let v=if code&16!=0{(edge[a]+edge[a+1]+1)/2}else{(edge[a]+2*edge[a+1]+edge[(a+2).min(12)]+2)/4};
            *p.add(at((i%4)as i64,(i/4)as i64))=v as u8;
        }
    }else{
        let slope=|size:i64,horizontal:bool|{
            let r=size/2;let c=r-1;
            let value=|k|if horizontal {get(k,-1)} else {get(-1,k)};
            let sum=(1..=r).map(|k|k as i32*(value(c+k)-value(c-k))).sum::<i32>();
            if r==4{(17*sum+16)>>5}else{(5*sum+32)>>6}
        };
        let (dx,dy)=(slope(8,true),slope(h as i64,false));
        let base=16*(get(7,-1)+get(-1,h as i64-1)+1)-3*dx-(h as i32/2-1)*dy;
        for y in 0..h as i64{for x in 0..8{
            let value=((base+x as i32*dx+y as i32*dy)>>5).clamp(0,(1<<depth)-1);
            let i=at(x,y);*p.add(i)=value as u8;if unit==2 {*p.add(i+1)=(value>>8)as u8;}
        }}
    }
    *out=h*columns;
    true
}
