// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod range{include!("ranges.rs");}use range::*;
type Pixel=[u8;4];const MARK:[u8;8]=[0,0,0,0,0,0,0,1];
fn hash(p:Pixel)->usize{(3*p[0] as usize+5*p[1] as usize+7*p[2] as usize+11*p[3] as usize)&63}
fn dims(w:u64,h:u64)->bool{w>0&&h>0&&w<=i32::MAX as u64&&h<=i32::MAX as u64&&(w+128)*(h+128)<=0xfffffff}
fn decode(s:&[u8],d:&mut[u8])->Option<usize>{
    if s.len()<23||s[..4]!=*b"qoif"||s[s.len()-8..]!=MARK{return None;}
    let be=|i|u32::from_be_bytes(s[i..i+4].try_into().unwrap())as u64;
    let(w,h,ch)=(be(4),be(8),s[12]);if !dims(w,h)||!matches!(ch,3|4)||s[13]>1||(d.len()as u64)<4*w*h||w*4>0x80000000{return None;}
    let target=&mut d[..(4*w*h)as usize];let mut table=[[0;4];64];let mut px=[0,0,0,255];let mut input=s[14..s.len()-8].iter().copied();let mut i=0;
    while i<target.len(){let op=input.next()?;let mut run=1;match op{
        254|255=>for v in px.iter_mut().take(if op==254{3}else{4}){*v=input.next()?;},
        0..=63=>px=table[op as usize],
        64..=127=>for c in 0..3{px[c]=px[c].wrapping_add((op>>(4-2*c))&3).wrapping_sub(2);},
        128..=191=>{let g=(op&63).wrapping_sub(32);let b=input.next()?;px[0]=px[0].wrapping_add(g).wrapping_add(b>>4).wrapping_sub(8);
            px[1]=px[1].wrapping_add(g);px[2]=px[2].wrapping_add(g).wrapping_add(b&15).wrapping_sub(8);},
        _=>run=(op-191)as usize}
        let span=target.get_mut(i..i+4*run)?;table[hash(px)]=px;let mut output=px;if ch==3{output[3]=255;}
        for p in span.chunks_exact_mut(4){p.copy_from_slice(&output);}i+=4*run;
    }
    input.next().is_none().then_some(i)
}
fn encode(s:&[u8],d:&mut[u8],w:u64,h:u64)->Option<usize>{
    if !dims(w,h)||s.len() as u64!=4*w*h||w*4>0x80000000||d.len()<23{return None;}
    d[..4].copy_from_slice(b"qoif");d[4..8].copy_from_slice(&(w as u32).to_be_bytes());d[8..12].copy_from_slice(&(h as u32).to_be_bytes());d[12]=4;d[13]=0;
    let mut i=14;let mut put=|v:u8|{*d.get_mut(i)?=v;i+=1;Some(())};let mut old=[0,0,0,255];let mut run=0;let mut index=[[0;4];64];
    for pix in s.chunks_exact(4){let p:Pixel=pix.try_into().unwrap();if p==old{run+=1;if run==62{put(253)?;run=0;}continue;}
        if run!=0{put(191+run)?;run=0;}let j=hash(p);if index[j]==p{put(j as u8)?;}else{
            index[j]=p;let dr=p[0].wrapping_sub(old[0]);let dg=p[1].wrapping_sub(old[1]);let db=p[2].wrapping_sub(old[2]);
            let(red,green,blue)=(dr.wrapping_add(2),dg.wrapping_add(2),db.wrapping_add(2));
            let(gr,rg,bg)=(dg.wrapping_add(32),dr.wrapping_sub(dg).wrapping_add(8),db.wrapping_sub(dg).wrapping_add(8));
            if p[3]==old[3]&&red<4&&green<4&&blue<4{put(64+16*red+4*green+blue)?;}
            else if p[3]==old[3]&&gr<64&&rg<16&&bg<16{put(128+gr)?;put(16*rg+bg)?;}
            else{let count=if p[3]==old[3]{3}else{4};put(if count==3{254}else{255})?;for &b in &p[..count]{put(b)?;}}
        }old=p;
    }
    if run!=0{put(191+run)?;}for b in MARK{put(b)?;}Some(i)
}
