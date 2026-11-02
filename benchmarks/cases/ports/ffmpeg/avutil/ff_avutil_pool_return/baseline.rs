// SPDX-License-Identifier: LGPL-2.1-or-later
use std::{ffi::c_void,sync::atomic::{AtomicU32,Ordering}};
#[repr(C)]
struct Pool{mutex:*mut c_void,head:*mut Entry,references:AtomicU32,closed:*mut u64}
#[repr(C)]
struct Entry{pool:*mut Pool,next:*mut Entry,bytes:*mut u8,drops:*mut u64}
extern "C"{fn pthread_mutex_lock(m:*mut c_void)->i32;fn pthread_mutex_unlock(m:*mut c_void)->i32;
           fn pthread_mutex_destroy(m:*mut c_void)->i32;fn free(p:*mut c_void);}
#[no_mangle]
pub unsafe extern "C" fn put(handle:usize,out:&mut u64)->bool {
    let e=handle as *mut Entry;let p=(*e).pool;
    if pthread_mutex_lock((*p).mutex)!=0{return false;}
    (*e).next=(*p).head;(*p).head=e;
    if pthread_mutex_unlock((*p).mutex)!=0{return false;}
    if (*p).references.fetch_sub(1,Ordering::AcqRel)==1 {
        while !(*p).head.is_null(){let cached=(*p).head;(*p).head=(*cached).next;
            *(*cached).drops+=1;free((*cached).bytes.cast());free(cached.cast());}
        pthread_mutex_destroy((*p).mutex);*(*p).closed+=1;free((*p).mutex);free(p.cast());
    }
    *out=0;true
}
