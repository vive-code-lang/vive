avcc_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
avcc_renames := -Dff_isom_write_avcc=stock_isom_avcc \
                -Dff_avc_write_annexb_extradata=stock_avc_annex \
                -Dff_avc_decode_sps=stock_avc_sps

avcc-client: $(avcc_probe) $(AVCC_STOCK_SRC)/libavformat/avc.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" $(avcc_renames) -c "$(AVCC_STOCK_SRC)/libavformat/avc.c" -o stock-format-avc.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(avcc_probe)" -o avcc-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) avcc-client.o stock-format-avc.o $(FF_EXTRALIBS))
