xco_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
x264-options-probe: $(xco_probe) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" '-DXCO_PINNED_WRAPPER="$(STOCK_SOURCE)/libavcodec/libx264.c"' -c "$<" -o x264-options-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) x264-options-probe.o $(FF_EXTRALIBS))
