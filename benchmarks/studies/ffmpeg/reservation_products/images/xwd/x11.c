/* Draw through Xlib and read back the X server's actual pixels and colormap. */
#include <X11/Xlib.h>
#include <X11/Xutil.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char **argv){
    if(argc!=5)return 2;
    Display *d=XOpenDisplay(argv[1]);if(!d)return 3;
    int screen=DefaultScreen(d),w=DisplayWidth(d,screen),h=DisplayHeight(d,screen);
    Window root=RootWindow(d,screen);GC gc=XCreateGC(d,root,0,NULL);Colormap map=DefaultColormap(d,screen);
    XColor colors[64];
    for(int k=0;k<64;k++){
        colors[k].red=(k*37U&255)*257;colors[k].green=(k*73U&255)*257;colors[k].blue=(k*109U&255)*257;
        if(!XAllocColor(d,map,&colors[k]))colors[k].pixel=BlackPixel(d,screen);
    }
    for(int y=0;y<h;y+=3)for(int x=0;x<w;x+=5){int k=(x/5+y*3)%64;XSetForeground(d,gc,colors[k].pixel);XFillRectangle(d,root,gc,x,y,5,3);}
    XSync(d,False);
    XImage *image=XGetImage(d,root,0,0,w,h,AllPlanes,ZPixmap);if(!image)return 4;
    XColor *row=calloc(w,sizeof(*row));FILE *rgb=fopen(argv[3],"wb"),*indices=fopen(argv[4],"wb");if(!row||!rgb||!indices)return 5;
    for(int y=0;y<h;y++){
        for(int x=0;x<w;x++)row[x].pixel=XGetPixel(image,x,y);
        XQueryColors(d,map,row,w);
        for(int x=0;x<w;x++){
            unsigned char p[3]={row[x].red>>8,row[x].green>>8,row[x].blue>>8};
            fwrite(p,1,3,rgb);unsigned long v=row[x].pixel;unsigned char be[4]={v>>24,v>>16,v>>8,v};fwrite(be,1,4,indices);
        }
    }
    fclose(rgb);fclose(indices);free(row);
    char path[4096];snprintf(path,sizeof(path),"%s/Xvfb_screen0",argv[2]);FILE *in=fopen(path,"rb");
    snprintf(path,sizeof(path),"%s/server.xwd",argv[2]);FILE *out=fopen(path,"wb");if(!in||!out)return 6;
    unsigned char buf[8192];size_t n;while((n=fread(buf,1,sizeof(buf),in)))fwrite(buf,1,n,out);fclose(in);fclose(out);
    printf("depth=%d bpp=%d width=%d height=%d stride=%d visual=%d byte_order=%d bit_order=%d\n",DefaultDepth(d,screen),image->bits_per_pixel,w,h,image->bytes_per_line,DefaultVisual(d,screen)->class,image->byte_order,image->bitmap_bit_order);
    XDestroyImage(image);XFreeGC(d,gc);XCloseDisplay(d);return 0;
}
