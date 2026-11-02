mod views;
use views::*;
extern "C"{
    fn vrv_get_packet(h:u64,n:u64,pos:*mut u64,why:*mut u64)->bool;
    fn vrv_new_packet(h:u64,n:u64,pos:*mut u64,why:*mut u64)->bool;
    fn vrv_read_row(h:u64,off:u64,n:u64,got:*mut u64,why:*mut u64)->bool;
    fn vrv_skip(h:u64,n:u64)->bool;fn vrv_zero(h:u64,at:u64,n:u64)->bool;
}
#[no_mangle]
pub unsafe extern "C" fn rust_format_rawvideo(h:u64,p:*const u8,len:usize,planes:u64,packet:u64,physical:u64,padded:u64,eof:u64,pts:*mut u64,status:*mut u64,corrupt:*mut u64)->bool{
    if !admit([read(p,len),out(pts),out(status),out(corrupt)]){return false}
    let(mut pos,mut why,mut stamp,mut damaged,mut off)=(0,0,0,0,0u64);
    let opened=if padded!=0{vrv_new_packet(h,packet,&mut pos,&mut why)}else{vrv_get_packet(h,packet,&mut pos,&mut why)};
    if opened{let divisor=if padded!=0{physical}else{packet};if divisor==0{return false}
        stamp=if padded==0 && pos>i64::MAX as u64{0u64.wrapping_sub(0u64.wrapping_sub(pos)/divisor)}else{pos/divisor};
        if padded!=0{let plan=bytes(p,len);'packet: {
            for i in 0..planes{let at=i.wrapping_mul(12) as usize;let Some(row)=plan.get(at..).and_then(|s|s.get(..12))else{return false};
                let u=|at:usize|u32::from_le_bytes(row[at..at+4].try_into().unwrap()) as u64;
                let(width,stride,rows)=(u(0),u(4),u(8));if width>stride{return false}
                for _ in 0..rows{if off>packet || width>packet-off{return false}let mut got=0;
                    if !vrv_read_row(h,off,width,&mut got,&mut why) && (why!=eof || off==0){break 'packet}
                    if got!=width{if !vrv_zero(h,off,packet-off){return false}damaged=1;why=0;break 'packet}
                    if !vrv_skip(h,stride-width){return false}off+=width;
                }
            } if off>packet || (off<packet && !vrv_zero(h,off,packet-off)){return false}
        }}
    } *pts=stamp;*status=why;*corrupt=damaged;true
}
