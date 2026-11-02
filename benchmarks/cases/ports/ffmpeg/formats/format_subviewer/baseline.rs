mod views;
use views::*;
include!("subviewer_clock.rs");
#[no_mangle]
pub unsafe extern "C" fn rust_format_subviewer(p:*const u8,n:usize,max:u64,count:*mut u64,kind:*mut u64,pts:*mut u64,span:*mut u64,effect:*mut u64)->bool{
    if !admit([read(p,n),out(count),out(kind),out(pts),out(span),out(effect)]){return false}let b=bytes(p,n);
    let b=if matches!(b.last(),Some(b'\r'|b'\n')){&b[..b.len()-1]}else{b};
    let(mut t,mut d,mut e)=(0,0,0);
    let k=if b.starts_with(b"[") && !b.starts_with(b"[br]"){
        if [b"[COLF]".as_slice(),b"[SIZE]",b"[FONT]",b"[STYLE]"].iter().any(|tag|b.windows(tag.len()).any(|w|w==*tag)){3}
        else if b.starts_with(b"[END INFORMATION]") || b.starts_with(b"[SUBTITLE]"){6}
        else if b.starts_with(b"[INFORMATION]"){5}else{4}
    }else if let Some((a,z,_))=clock(b,max,false,&mut e){t=a;d=z;2}else{u64::from(!b.is_empty())};
    *count=b.len() as u64;*kind=k;*pts=t;*span=d;*effect=e;true
}
