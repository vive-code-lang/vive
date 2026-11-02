mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_amr_parser(p:*const u8,n:usize,wide:u64,channels:u64,complete:u64,missing:u64,mut rate:u64,d:*mut u8,cap:usize)->bool{
    const WIDTH:[u64;32]=[13,14,16,18,20,21,27,32,6,1,1,1,1,1,1,1,18,24,33,37,41,47,51,59,61,6,1,1,1,1,1,1];
    if !admit([read(p,n),write(d,cap)]) || cap<56{return false}
    let src=bytes(p,n);let state=std::slice::from_raw_parts_mut(d,56);
    let get=|at:usize|u64::from_le_bytes(state[8*at..8*at+8].try_into().unwrap());
    let(mut cursor,mut carry,mut next,mut sum,mut count)=(get(3),get(4),n as u64,get(5),get(6));
    if complete==0 {let mut at=0u64;let mut partial=false;
        while cursor<channels{let width=if carry!=0{carry-1}else{let toc=src.get(at as usize).copied().unwrap_or(0);
            let Some(width)=WIDTH.get(((wide<<4)+((toc>>3)&15) as u64) as usize)else{return false};*width};
            at=at.wrapping_add(width);if at>=n as u64{carry=at-n as u64+1;partial=true;break}carry=0;cursor+=1;
        }
        next=if partial{missing}else{cursor=cursor.checked_rem(channels).unwrap_or(0);if carry!=0{missing}else{at}};
        let blocks=count.wrapping_add(1);if next!=missing && sum<u64::MAX-next && blocks!=0{sum+=next;count=blocks;rate=(sum/count).wrapping_mul(400)}
    }
    for (i,v) in [next,if wide!=0{320}else{160},rate,cursor,carry,sum,count].into_iter().enumerate(){state[8*i..8*i+8].copy_from_slice(&v.to_le_bytes())}true
}
