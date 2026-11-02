mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_vorbis_packet(first:u64,count:u64,long_modes:u64,mode_mask:u64,prev_mask:u64,small:u64,large:u64,prior:u64,prior_flags:u64,duration:*mut u64,next:*mut u64,flags:*mut u64)->bool{
    if !admit([out(duration),out(next),out(flags)]){return false}if first&1!=0{*duration=0;*next=prior;*flags=prior_flags|match first{1=>1,3=>2,5=>4,_=>0};return true}
    let mode=if count==1{0}else{(first&mode_mask)>>1};if mode>=count{return false}
    let (block,last)=if long_modes.wrapping_shr(mode as u32)&1!=0{(large,if first&prev_mask!=0{large}else{small})}else{(small,prior)};
    *duration=block.wrapping_add(last)>>2;*next=block;*flags=prior_flags;true
}
