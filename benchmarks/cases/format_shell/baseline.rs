extern "C" {
    fn vp_open(out:*mut u64)->bool; fn vp_info(demux:u64)->bool; fn vp_close(demux:u64)->bool;
    fn vp_alloc(out:*mut u64)->bool; fn vp_read(demux:u64,packet:u64,error:*mut u64)->bool;
    fn vp_fields(packet:u64,stream:*mut u64,pts:*mut u64,dts:*mut u64,duration:*mut u64,size:*mut u64,flags:*mut u64)->bool;
    fn vp_unref(packet:u64)->bool; fn vp_free(packet:u64)->bool;
    fn vp_write(count:u64,stream:u64,pts:u64,dts:u64,duration:u64,size:u64,flags:u64)->bool;
    fn format_shell_fixture(stats:*mut u64, next_failure:u64);
}
#[no_mangle]
pub unsafe extern "C" fn rust_shell_fixture(stats:*mut u64,next_failure:u64) { format_shell_fixture(stats,next_failure); }
#[no_mangle]
pub unsafe extern "C" fn rust_format_shell(selected:u64,limit:u64,result:*mut u64)->bool {
    let (mut demux,mut packet,mut count)=(0,0,0);
    if !vp_open(&mut demux) { return false; }
    let mut ok=vp_info(demux);
    if ok && limit!=0 {
        ok=vp_alloc(&mut packet);
        if ok {
            while ok && count<limit {
                let (mut error,mut stream,mut pts,mut dts,mut duration,mut size,mut flags)=(0,0,0,0,0,0,0);
                if !vp_read(demux,packet,&mut error) { ok=error==0; break; }
                ok=vp_fields(packet,&mut stream,&mut pts,&mut dts,&mut duration,&mut size,&mut flags);
                if !vp_unref(packet) { ok=false; }
                if ok && (selected==u64::MAX || selected==stream) {
                    ok=vp_write(count,stream,pts,dts,duration,size,flags); count+=1;
                }
            }
            if !vp_free(packet) { ok=false; }
        }
    }
    if !vp_close(demux) { ok=false; }
    if ok { result.write(count); }
    ok
}
