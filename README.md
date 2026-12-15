# Genus-one search: data and scripts / Genus-bir arayışı: veri ve betikler

**TR.** Bu klasör, laboratuvarın genus-bir kartındaki ve `example.html` sayfasındaki sonuçların yeniden üretilmesi içindir.

- `certificates.json`: yazılım sürümleri (SnapPy 3.3.2, Regina 7.4, Python 3.13), binding doldurma eğimleri ve onları sertifikalayan bağıntılar, dört örnek için tam veriler (kelime, eğimler, H₁, Twister üçgenlemesinin ve hedefin Regina izomorfizma imzaları, ortak imza, Lefschetz Gram matrisi, eylemsizlik, Smith çarpanları, bağlama formuna göre yön, hedef plumbing matrisi) ve beş hedef için arama kayıtları (aranan aile, uzunluk sınırları, sayılan kelimeler, H₁ ve TV eşleşmeleri, bulunan her kelimenin yön ve sertifika durumu).
- Aranan aile: S₁,ₖ üzerinde Labruère–Paris eğrileri a₀, …, a_{k−1}, b₁ boyunca pozitif Dehn twist kelimeleri, döngüsel kaydırmaya kadar. k = 1 için uzunluk ≤ 10 (kontrol), k = 2 için ≤ 12, k = 3 için ≤ 10 (M(−3; 2/3⁴) için önceki turda k = 2 ≤ 13, k = 3 ≤ 11).
- Süzgeçler: varyasyon haritasıyla H₁; Turaev–Viro (r = 5, 7; M(−2; 1/3⁴) için r = 4, 6, çünkü r = 5, 7'de hedefte sıfır); Lefschetz kafesinin bağlama formu (±hedef); negatif tanımlı dolgularda d-invariant eşitsizliği; sonunda Regina'da yeniden üçgenleme ile ortak izomorfizma imzası.
- Çalıştırma: `pip install snappy regina sympy`, sonra `python3 calib.py` (eğim sertifikaları), `python3 run_target.py D` (bir hedef), `python3 cert.py` (sertifika dosyası).

**EN.** This folder reproduces the results in the laboratory's genus-one card and on `example.html`.

- `certificates.json`: software versions (SnapPy 3.3.2, Regina 7.4, Python 3.13), the binding filling slopes and the relations that certify them, full data for four examples (word, slopes, H₁, Regina isomorphism signatures of the Twister triangulation and of the target, the common signature, Lefschetz Gram matrix, inertia, Smith factors, orientation from the linking form, target plumbing matrix) and search records for five targets (family searched, length bounds, words enumerated, H₁ and TV matches, orientation and certificate status of every word found).
- Family searched: positive Dehn twist words in the Labruère–Paris curves a₀, …, a_{k−1}, b₁ on S₁,ₖ, up to cyclic rotation. Length ≤ 10 for k = 1 (control), ≤ 12 for k = 2, ≤ 10 for k = 3 (for M(−3; 2/3⁴) the previous round used k = 2 ≤ 13, k = 3 ≤ 11).
- Filters: H₁ via the variation map; Turaev–Viro (r = 5, 7; r = 4, 6 for M(−2; 1/3⁴), where r = 5, 7 vanish on the target); the linking form of the Lefschetz lattice (± target); the d-invariant inequality for negative definite fillings; finally a common isomorphism signature of retriangulations in Regina.
- Running: `pip install snappy regina sympy`, then `python3 calib.py` (slope certificates), `python3 run_target.py D` (one target), `python3 cert.py` (the certificate file).
