#include "observe.h"
#include <assert.h>
#include "selected.c"
void compare_one(size_t n,unsigned shape,unsigned method) {
    vv_buffer buf;
    assert(vv_buffer_init(&buf,n,sizeof(uint64_t)));
    uint64_t *input=(uint64_t *)buf.data;
    for(size_t i=0;i<n;++i)input[i]=shape==0?i:i/4;
    buf.len=n;
    uint64_t calls=0;
    clock_begin();
    bool ok=xatu_dedup_region(&buf,method,&calls);
    clock_end();
    assert(ok && buf.data==input);
    verify_words((const uint64_t *)buf.data,buf.len,calls);
    vv_buffer_free(&buf);
}
uint64_t stock_entry(size_t n,unsigned shape,unsigned method) {
    uint64_t h=0;
    assert(vive_dedup_work(n,shape,method,0,&h));
    return h;
}
