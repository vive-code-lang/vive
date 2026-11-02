/* Read-only AVIO source with controllable delivery and injected read errors. */
typedef struct Reader {const uint8_t *data; int64_t n,pos,error_at; int chunk,reads,seeks;} Reader;
static int get(void *p, uint8_t *buf, int n) {
    Reader *r=p; r->reads++;
    if (r->error_at>=0 && r->pos>=r->error_at) return AVERROR(EIO);
    if (r->pos>=r->n) return AVERROR_EOF;
    int64_t remain=r->n-r->pos;
    if (r->error_at>=0 && r->error_at-r->pos<remain) remain=r->error_at-r->pos;
    if (n>remain) n=remain;
    if (r->chunk>0 && n>r->chunk) n=r->chunk;
    memcpy(buf,r->data+r->pos,n);r->pos+=n;return n;
}
static int64_t seek_cb(void *p, int64_t off, int how) {
    Reader *r=p;r->seeks++;
    if (how==AVSEEK_SIZE) return r->n;
    int64_t pos=how==SEEK_SET?off:how==SEEK_CUR?r->pos+off:how==SEEK_END?r->n+off:-1;
    if (pos<0 || pos>r->n) return AVERROR(EINVAL);
    return r->pos=pos;
}
