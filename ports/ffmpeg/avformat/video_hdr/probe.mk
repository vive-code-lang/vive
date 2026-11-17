hdr_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
hdr_includes := -DHAVE_AV_CONFIG_H -DBUILDING_avformat -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavformat"
define HDR_PROBE_OBJECT
vhdr-$(1).o: $(hdr_probe) libavformat/$(1).o
	$$(CC) $$(CPPFLAGS) $$(CFLAGS) $$(hdr_includes) -D$(2) -c "$(hdr_probe)" -o $$@
endef
$(eval $(call HDR_PROBE_OBJECT,mov,HDR_MOV_READ))
$(eval $(call HDR_PROBE_OBJECT,movenc,HDR_MOV_WRITE))
$(eval $(call HDR_PROBE_OBJECT,matroskadec,HDR_MKV_READ))
$(eval $(call HDR_PROBE_OBJECT,matroskaenc,HDR_MKV_WRITE))
vhdr_objects := vhdr-mov.o vhdr-movenc.o vhdr-matroskadec.o vhdr-matroskaenc.o
video-hdr-probe: $(hdr_probe) $(vhdr_objects) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(hdr_includes) -c "$(hdr_probe)" -o vhdr-main.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vhdr-main.o $(vhdr_objects) $(FF_EXTRALIBS))
