#[repr(C)]
pub struct Owner { data: *const u64, len: usize }
#[repr(C)]
pub struct View { data: *const Owner, len: usize }
impl View {
    fn cells(&self) -> &[Owner] {
        // The shared driver keeps a non-null aligned pointer even for empty ranges.
        unsafe { std::slice::from_raw_parts(self.data, self.len) }
    }
}
#[no_mangle]
pub extern "C" fn first_endpoint(view: &View) -> usize {
    view.cells().first().map_or(0, |v| v as *const _ as usize)
}
#[no_mangle]
pub extern "C" fn last_endpoint(view: &View) -> usize {
    view.cells().last().map_or(0, |v| v as *const _ as usize)
}
#[no_mangle]
pub extern "C" fn empty_endpoint(view: &View) -> usize {
    usize::from(view.cells().is_empty())
}
