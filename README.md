# Open Book Lab

**TR.** Open book ayrışımları için iki dilli (Türkçe / İngilizce) bir hesap laboratuvarı ve yürünebilir bir WebXR kursu.

- `index.html`: Seifert M(e₀; r₁,…,r_k) → plumbing → H₁, d-invariantları, Stein yapılar ve d₃, Etnyre ve OSS düzlemsellik testleri, Gay–Mark tipi düzlemsel sayfa ve monodromi deneyi.
- `xr.html`: three.js / WebXR sahnesi. "Öğren" sekmesinde 11 ders var: S³'teki klasik open book'lar, monodromi, Hopf bantları, stabilizasyon, Legendrian cerrahi ↔ Dehn twist, tightlık ve Stein. "Laboratuvar" sekmesinde Seifert ve torus tabanlı mapping torus kuleleri var.
- `engine.js`: iki sayfanın paylaştığı hesap çekirdeği.

**GitHub Pages:** üç dosyayı bir deponun köküne (ya da bir klasöre) koy, Settings → Pages'tan yayımla. Kulaklıkta (ör. Quest Browser) `xr.html` adresini aç ve "VR'a gir"e bas. WebXR, HTTPS üzerinden ve çerçeve (iframe) olmadan açıldığında çalışır.

---

**EN.** A bilingual (Turkish / English) computation lab and walkable WebXR course on open book decompositions.

- `index.html`: Seifert M(e₀; r₁,…,r_k) → plumbing → H₁, d-invariants, Stein structures and d₃, Etnyre and OSS planarity tests, Gay–Mark type planar page and a monodromy experiment.
- `xr.html`: three.js / WebXR scene. The "Learn" tab has 11 lessons: the classical open books of S³, monodromy, Hopf bands, stabilization, Legendrian surgery ↔ Dehn twists, tightness and Stein fillability. The "Lab" tab has mapping-torus towers for Seifert and torus-base examples.
- `engine.js`: the computation core shared by both pages.

**GitHub Pages:** put the three files at the root of a repository (or in a folder) and publish from Settings → Pages. On a headset (e.g. Quest Browser) open `xr.html` and press "Enter VR". WebXR works when the page is served over HTTPS and not inside a frame.

three.js r147 is loaded from cdn.jsdelivr.net.
