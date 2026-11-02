mod range{include!("ranges.rs");}use range::*;
fn walk(s:&[u8],mut dst:Option<&mut[u8]>,w:usize,h:usize,pitch:usize,flip:bool)->Option<usize>{
    let half=|p|u16::from_be_bytes([s[p],s[p+1]]) as usize;
    let partial=half(4)&8!=0;if partial&&s.len()<14{return None;}
    let (first,rows,mut p)=if partial{(half(6),half(10),14)}else{(0,h,6)};
    if first+rows>h{return None;}let mut changed=0;
    for r in first..first+rows{let skip=*s.get(p)? as usize;p+=1;
        if skip==0{return (p==s.len()).then_some(changed);}
        let mut col=skip-1;if col>w{return None;}
        loop{let op=*s.get(p)? as usize;p+=1;if op==255{break;}
            if op==0{let v=*s.get(p)? as usize;p+=1;col+=v.checked_sub(1)?;if col>w{return None;}continue;}
            let run=if op<128{op}else{256-op};if run>w-col{return None;}
            let size=if op<128{3*run}else{3};let data=s.get(p..p+size)?;
            if let Some(ref mut d)=dst{let at=(if flip{h-1-r}else{r})*pitch+col*3;let span=&mut d[at..at+3*run];
                if op<128{span.copy_from_slice(data)}else{for px in span.chunks_exact_mut(3){px.copy_from_slice(data);}}}
            p+=size;col+=run;changed+=run;
        }
    }Some(changed)
}
#[no_mangle]pub unsafe extern "C" fn rust_video_qtrle(s:*const u8,n:usize,d:*mut u8,cap:usize,w:u64,h:u64,pitch:u64,flip:u64,out:*mut u64)->bool{
    if !admitted([read(s,n),write(d,cap),result(out)])||w==0||h==0||w>i32::MAX as u64||h>i32::MAX as u64||n<4{return false;}
    let s=std::slice::from_raw_parts(s,n);let end=(u32::from_be_bytes(s[..4].try_into().unwrap())&0x3fffffff)as usize;
    if end<4||end>n{return false;}if end<8{out.write(0);return true;}
    let s=&s[..end];let Some(changed)=walk(s,None,w as usize,h as usize,pitch as usize,flip!=0)else{return false;};
    if changed!=0{if flip>1||pitch>0x80000000||3*w>pitch||(cap as u64)<(h-1)*pitch+3*w{return false;}
        walk(s,Some(std::slice::from_raw_parts_mut(d,cap)),w as usize,h as usize,pitch as usize,flip!=0);}
    out.write(if changed==0{0}else if changed as u64==w*h{2}else{1});true
}
