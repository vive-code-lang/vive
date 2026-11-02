mod views;
use views::{admit,read,write};
#[no_mangle]
pub unsafe extern "C" fn rust_format_jfif_header(dst:*mut u8,cap:usize,
    dc_y:*const u8,y:usize,dc_c:*const u8,c:usize,dc:*const u8,d:usize,
    ac_y:*const u8,ay:usize,ac_y_codes:*const u8,ayc:usize,
    ac_c:*const u8,ac:usize,ac_c_codes:*const u8,acc:usize)->bool {
    if !admit([write(dst,cap),read(dc_y,y),read(dc_c,c),read(dc,d),read(ac_y,ay),
               read(ac_y_codes,ayc),read(ac_c,ac),read(ac_c_codes,acc)]) { return false; }
    let header:[u8;24]=[255,216,255,224,0,16,74,70,73,70,0,1,1,0,0,0,0,0,0,0,255,196,1,162];
    let mut at=0;
    for width in [8,8,4,4] {
        if width>cap-at { return false; }
        std::ptr::copy_nonoverlapping(header.as_ptr().add(at),dst.add(at),width); at+=width;
    }
    for (id,extent,counts,count,codes,length) in [
        (0,29,dc_y,y,dc,d),(1,29,dc_c,c,dc,d),(16,179,ac_y,ay,ac_y_codes,ayc),(17,179,ac_c,ac,ac_c_codes,acc),
    ] {
        if extent>cap-at { return false; }
        dst.add(at).write(id);
        if count>16 { return false; }
        if count!=0 { std::ptr::copy_nonoverlapping(counts,dst.add(at+1),count); }
        if length>extent-17 { return false; }
        if length!=0 { std::ptr::copy_nonoverlapping(codes,dst.add(at+17),length); }
        at+=extent;
    }
    true
}
