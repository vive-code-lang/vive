// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
fn signed(bytes:&[u8])->i64{
    let raw=bytes.iter().rev().fold(0i64,|n,b|(n<<8)|i64::from(*b));
    let sign=1i64<<(8*bytes.len()-1);(raw^sign)-sign
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_flac_plan(src:*const u8,len:usize,stride:u64,mode:u64,unit:u64,
    count:u64,width:u64,kind:&mut u64,rice:&mut u64,lower:&mut u64,bits:&mut u64)->bool{
    let need=if mode<8{(mode+1)*unit}else{2*unit};
    if count==0||need>len as u64||(count>1&&stride>(len as u64-need)/(count-1)){return false;}
    let data=unsafe{slice::from_raw_parts(src,len)};
    let unit=unit as usize;let mut history=[0i64;4];let mut sums=[0u64;5];
    for i in 0..count as usize{
        let start=i*stride as usize;
        let sample=|channel:usize|{let at=start+channel*unit;signed(&data[at..at+unit])};
        let mut x=match mode {0..=7=>sample(mode as usize),8=>sample(0)-sample(1),_ => (sample(0)+sample(1))>>1};
        for (order,sum) in sums.iter_mut().enumerate(){
            let folded=((x<<1)^(x>>63)) as u64;
            if i>=order{*sum=if folded>0xfffffffe{1u64<<63}else{*sum+folded};}
            if order<4{let old=std::mem::replace(&mut history[order],x);x-=old;}
        }
    }
    let (mut best,mut choice,mut param)=(8+width*count,1,0);
    if sums[1]==0{best=8+width;choice=0;}
    else{for (order,&total) in sums.iter().enumerate().take(count as usize){
        if total>=1u64<<63{continue;}
        let order=order as u64;
        for k in 0..=if width<=17{14}else{30}{
            let cost=18+width*order+(count-order)*(1+k)+(total>>k)+u64::from(k>14);
            if cost<best{best=cost;choice=8+order;param=k;}
        }
    }}
    *bits=best;*kind=choice;*rice=param;
    *lower=if choice>=8&&param!=0{best-(count-(choice-8)-1)}else{best};true
}
