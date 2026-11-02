mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_frames(tag:u64,align:u64,ch:u64,current:u64,frames:*mut u64)->bool{
    if !admit([out(frames)]){return false} *frames=match tag{
    0x33706d2e=>if current==576{576}else{1152},0x324d4451|0x434d4451=>ch<<11,
    0x0200736d=>{let header=ch.wrapping_mul(7);if ch==0 || align<header{return false}((align-header)<<1)/ch+2},
    0x3343414d|0x3643414d=>6,0x726d6173|0x6d736761|0x63626c69|0x706c6351=>160,0x3100736d=>320,0x31706d2e=>384,0x32706d2e=>1152,0x332d6361=>1536,_=>0};true
}
