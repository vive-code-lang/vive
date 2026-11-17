/* SPDX-License-Identifier: LGPL-2.1-or-later */
package org.vive.ffmpeg.content;

import android.content.ContentProvider;
import android.content.ContentValues;
import android.database.Cursor;
import android.net.Uri;
import android.os.ParcelFileDescriptor;
import java.io.File;
import java.io.FileNotFoundException;
import java.io.IOException;
import java.io.OutputStream;
import java.util.ArrayList;

public class Files extends ContentProvider {
    static final ArrayList<String> requests = new ArrayList<>();

    @Override public boolean onCreate() { return true; }

    @Override public ParcelFileDescriptor openFile(Uri uri, String mode) throws FileNotFoundException {
        String name = uri.getLastPathSegment();
        requests.add(name + "=" + mode);
        if (name.equals("missing")) throw new FileNotFoundException(name);
        if (name.equals("unavailable")) return null;
        if (name.equals("pipe")) {
            try {
                ParcelFileDescriptor[] pair = ParcelFileDescriptor.createPipe();
                try (OutputStream stream = new ParcelFileDescriptor.AutoCloseOutputStream(pair[1])) {
                    stream.write(new byte[] { 0, 1, 127, (byte)255 });
                }
                return pair[0];
            } catch (IOException e) {
                throw new FileNotFoundException(e.getMessage());
            }
        }
        return ParcelFileDescriptor.open(new File(getContext().getFilesDir(),name),
                                         ParcelFileDescriptor.parseMode(mode));
    }

    @Override public Cursor query(Uri uri, String[] projection, String selection, String[] args, String order) { return null; }
    @Override public String getType(Uri uri) { return "application/octet-stream"; }
    @Override public Uri insert(Uri uri, ContentValues values) { throw new UnsupportedOperationException(); }
    @Override public int delete(Uri uri, String selection, String[] args) { throw new UnsupportedOperationException(); }
    @Override public int update(Uri uri, ContentValues values, String selection, String[] args) { throw new UnsupportedOperationException(); }
}
