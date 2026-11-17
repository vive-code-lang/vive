motion_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
vvc-motion-edge-probe: $(motion_probe_source) $(STOCK_SOURCE)/libavcodec/vvc/inter.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" \
	    '-DMOTION_STOCK_SOURCE="$(STOCK_SOURCE)/libavcodec/vvc/inter.c"' \
	    -Dff_vvc_predict_inter=stock_vvc_predict_inter -Dff_vvc_predict_ciip=stock_vvc_predict_ciip \
	    -c "$<" -o vvc-motion-edge-oracle.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$<" -o vvc-motion-edge-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-motion-edge-oracle.o vvc-motion-edge-client.o $(FF_EXTRALIBS))
