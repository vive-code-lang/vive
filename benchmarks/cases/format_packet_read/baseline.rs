mod views;
use views::*;
extern "C"{fn ff_vive_packet_read(io:u64,packet:u64,size:u64,status:*mut u64,flags:*mut u64)->bool;fn ff_vive_packet_publish(packet:u64,flags:u64,stream:u64)->bool;}
#[no_mangle]
pub unsafe extern "C" fn rust_format_packet_read(io:u64,packet:u64,size:u64,corrupt:u64,result:*mut u64)->bool{
    if !admit([out(result)]){return false}let(mut status,mut flags)=(0,0);
    if !ff_vive_packet_read(io,packet,size,&mut status,&mut flags) || !ff_vive_packet_publish(packet,flags&!corrupt,0){return false}
    *result=status;true
}
