// SPDX-License-Identifier: LGPL-2.1-or-later
use std::{ffi::c_void,ptr,sync::atomic::{AtomicU32,Ordering}};
#[repr(C)]
struct Storage{refs:AtomicU32,data:*mut u8,released:*mut u64}
#[repr(C)]
struct View{storage:*mut Storage}
#[repr(C)]
struct Frame{fixed:[*mut View;8],extra:*mut *mut View,hardware:*mut View,opaque:*mut View,count:usize,
            side:*mut c_void,metadata:*mut c_void,private_data:*mut c_void,external_data:*mut c_void,layout:*mut c_void,format:i32}
extern "C" { fn free(ptr:*mut c_void); }
unsafe fn release(slot:&mut *mut View) {
    let old=std::mem::replace(slot,ptr::null_mut());
    if !old.is_null() {
        let storage=(*old).storage;free(old.cast());
        if (*storage).refs.fetch_sub(1,Ordering::AcqRel)==1 {
            *(*storage).released+=1;free((*storage).data.cast());free(storage.cast());
        }
    }
}
#[no_mangle]
pub unsafe extern "C" fn unref_frame(handle:usize,out:&mut u64)->bool {
    if let Some(f)=(handle as *mut Frame).as_mut() {
        free(f.side);
        for slot in &mut f.fixed {release(slot);}
        let mut i=0;
        while !f.extra.is_null() && i<f.count {release(&mut *f.extra.add(i));i+=1;}
        free(f.extra.cast());free(f.metadata);release(&mut f.hardware);release(&mut f.opaque);
        free(f.private_data);free(f.external_data);free(f.layout);
        ptr::write_bytes(f,0,1);f.format=-1;
    }
    *out=0;true
}
