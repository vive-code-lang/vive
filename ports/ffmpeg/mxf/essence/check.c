/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile in each registered reader to compare the exact AVIO cursor, errors and bytes. */
#include "libavformat/mxfdec.c"

static void report(const char *kind, int a, int b, AVIOContext *pb, AVPacket *pkt, int ret)
{
    printf("%s %d %d %d %"PRId64" %d %d ",kind,a,b,ret,avio_tell(pb),pkt->stream_index,pkt->size);
    for(int i=0;i<pkt->size;i++)printf("%02x",pkt->data[i]);
    putchar('\n');
    av_packet_unref(pkt);
}

int main(void)
{
    AVFormatContext *s=avformat_alloc_context();
    AVStream *st=avformat_new_stream(s,NULL);
    AVPacket *pkt=av_packet_alloc();
    MXFContext m={.fc=s};
    MXFTrack track={0};
    FFIOContext io;
    uint8_t data[256],key[16],iv[16];
    struct AVAES *encoder=av_aes_alloc();
    av_log_set_level(AV_LOG_QUIET);
    s->priv_data=&m;s->pb=&io.pub;st->priv_data=&track;
    for (int i=0;i<16;i++)key[i]=13*i+11;
    for(int n=0;n<=121;n++)
        for(int ch=0;ch<=9;ch++)
            for(int d=16;d<=32;d+=8) {
                for(int i=0;i<n;i++)data[i]=(17*i+31*n+7*ch)&255;
                ffio_init_read_context(&io,data,n);
                st->codecpar->ch_layout.nb_channels=ch;st->codecpar->bits_per_coded_sample=d;
                int ret=mxf_get_d10_aes3_packet(&io.pub,st,pkt,n);
                report("331M",ch,d,&io.pub,pkt,ret);
            }
    ffio_init_read_context(&io,data,sizeof(data));
    report("331M/oversize",0,0,&io.pub,pkt,mxf_get_d10_aes3_packet(&io.pub,st,pkt,61445));
    for(int cc=0;cc<=31;cc++)
        for(int mode=0;mode<17;mode++){
            memset(data,0,sizeof(data));
            AV_WB16(data,1);AV_WB16(data+2,9);data[5]=1;AV_WB16(data+6,17+cc*3);
            data[16]=0x61;data[17]=1;data[18]=13+cc*3;AV_WB16(data+19,0x9669);
            data[21]=13+cc*3;data[26]=0x72;data[27]=0xe0|cc;
            for(int i=0;i<cc*3;i++)data[28+i]=37*i+cc;
            data[28+cc*3]=0x74;
            int n=32+cc*3,declared=n+2;
            switch(mode){
            case 1:data[3]=11;break; case 2:data[3]=1;break; case 3:data[5]=8;break;
            case 4:data[16]++;break; case 5:data[17]++;break; case 6:data[19]++;break;
            case 7:data[26]++;break; case 8:data[21]=3;break;case 9:data[28+cc*3]++;break;
            case 10:declared=2;break;case 11:declared=8;break;case 12:n=27+cc*2;break;
            case 13:data[18]--;break;case 14:data[1]=2;data[3]=1;break;case 15:n=0;break;
            case 16:data[1]=0;break;
            }
            ffio_init_read_context(&io,data,n);
            int ret=mxf_get_eia608_packet(s,st,pkt,declared);
            report("436M",cc,mode,&io.pub,pkt,ret);
        }
    for(int mode=0;mode<19;mode++) for(int plain=0;plain<=16;plain+=4){
        KLVPacket klv={0};
        uint8_t *p=data, *context=p++, *plen=p++, *po=p;
        *context=0;*plen=8;AV_WB64(p,plain);p+=8;*p++=16;
        uint8_t *ul=p;memcpy(p,mxf_essence_element_key,12);memset(p+12,0,4);p+=16;
        *p++=8;uint8_t *orig=p;AV_WB64(p,plain+26);p+=8;
        uint8_t *code=p++;*code=64+plain;
        for(int i=0;i<16;i++)p[i]=iv[i]=173-i;
        p+=16;memcpy(p,"CHUKCHUKCHUKCHUK",16);
        av_aes_init(encoder,key,128,0);av_aes_crypt(encoder,p,p,1,iv,0);p+=16;
        for(int i=0;i<plain+32;i++)p[i]=121+3*i;
        av_aes_crypt(encoder,p+plain,p+plain,2,iv,0);p+=plain+32;
        int n=p-data;
        klv.length=n;
        switch(mode){
        case 1:key[1]^=3;break;case 2:break;case 3:*context=0x89;break;
        case 4:ul[0]^=1;break;case 5:AV_WB64(po,plain+60);break;case 6:AV_WB64(orig,0x80000000);break;
        case 7:*code=31;break;case 8:*code=34;break;case 9:n=code-data+20;break;
        case 10:n=code-data+35;break;case 11:n-=7;break;case 12:klv.length+=3;break;
        case 13:klv.length-=4;break;case 14:*plen=0x89;break;case 15:*code=0x89;break;
        case 16:p[-25]^=1;break;case 17:m.partitions_count=0;break;case 18:st->priv_data=NULL;break;
        }
        if(mode!=2){s->key=key;s->keylen=16;}else{s->key=NULL;s->keylen=0;}
        ffio_init_read_context(&io,data,n);
        int ret=mxf_decrypt_triplet(s,pkt,&klv);
        report("triplet",mode,plain,&io.pub,pkt,ret);
        if (mode==1)key[1]^=3;
        av_freep(&m.aesc);st->priv_data=&track;
    }
    av_free(encoder);s->priv_data=NULL;s->key=NULL;st->priv_data=NULL;av_packet_free(&pkt);avformat_free_context(s);
    return 0;
}
