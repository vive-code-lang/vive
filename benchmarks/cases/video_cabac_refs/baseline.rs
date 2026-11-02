// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_cabac_refs(src:*const u8,n:usize,plan:*mut u8,cap:usize,current:u64,picture:u64,
                                                long:u64,family:u64,past:*mut u64,count:*mut u64)->bool{
    if !admitted([read(src,n),write(plan,cap),result(past),result(count)]){return false;}
    let input=if n==0{&[]}else{std::slice::from_raw_parts(src,n)};
    let output=if cap==0{&mut [][..]}else{std::slice::from_raw_parts_mut(plan,cap)};
    let (mut used,mut before)=(0usize,0u64);
    if family==0{
        if n%4!=0||n>128||cap<n/4{return false;}
        let center=current as i32;let mut entries=[(0i32,0u8);32];let mut number=0;
        for (i,p) in input.chunks_exact(4).enumerate(){
            let v=i32::from_le_bytes(p.try_into().unwrap());
            if v==i32::MIN||(v==i32::MAX&&v>center){continue;}
            entries[number]=(v,i as u8);number+=1;
        }
        entries[..number].sort_unstable_by_key(|&(v,i)|{
            if v<=center{(0,-i64::from(v),-i16::from(i))}else{(1,i64::from(v),i16::from(i))}
        });
        for i in 0..number{
            if i>0&&entries[i].0==entries[i-1].0{continue;}
            output[used]=entries[i].1;used+=1;before+=u64::from(entries[i].0<=center);
        }
    }else{
        if family!=1||!matches!(picture,1|2|3)||long>1||n%5!=0||n/5>32||cap<(n/5)*(if picture==3{10}else{20}){return false;}
        let slots=n/5;let mut next=[0usize;2];
        while next[0]<slots||next[1]<slots{
            for (lane,slot) in next.iter_mut().enumerate(){
                let parity=if lane==0{picture as u8}else{picture as u8^3};
                while *slot<slots&&input[5*(*slot)]&parity==0{*slot+=1;}
                if *slot==slots{continue;}
                let base=if long==1{*slot as u32}else{u32::from_le_bytes(input[5*(*slot)+1..5*(*slot)+5].try_into().unwrap())};
                let dst=&mut output[10*used..10*used+10];dst[0]=*slot as u8;dst[1]=parity;dst[2..6].copy_from_slice(&base.to_le_bytes());
                let id=if parity==3{base}else{let Some(v)=base.checked_mul(2)else{return false};v+u32::from(lane==0)};
                dst[6..10].copy_from_slice(&id.to_le_bytes());*slot+=1;used+=1;
            }
        }
    }
    *past=before;*count=used as u64;true
}
